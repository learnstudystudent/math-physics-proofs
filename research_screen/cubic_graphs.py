"""Enumerate connected simple cubic graphs on eight vertices and their
connected three-sheeted covers. Pure Python. No unverified graph catalogues.
"""
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
from check_constants import require

P=list(permutations(range(3)))
M=[[P.index(tuple(q[i] for i in p)) for q in P] for p in P]
INV=[r.index(0) for r in M]


def edge(x,y):
    return (x,y) if x<y else (y,x)


def reach(n,edges):
    visited={0}
    while True:
        before=len(visited)
        for u,v in edges:
            if u in visited or v in visited: visited.update((u,v))
        if len(visited)==before: return len(visited)==n


def generate():
    """All completions of the 3-star at vertex 0."""
    def add(v,edges,rem):
        if v==8:
            if not any(rem) and reach(8,edges):yield tuple(edges)
            return
        for J in combinations([j for j in range(v+1,8) if rem[j]],rem[v]):
            r=rem.copy()
            r[v]=0
            for x in J:r[x]-=1
            yield from add(v+1,edges+[(v,j) for j in J],r)
    return set(add(1,[(0,j) for j in [1,2,3]],[0,2,2,2,3,3,3,3]))


def reduce_bases():
    todo=generate()
    reps={}
    while todo:
        G=min(todo)
        equiv=set()
        autos=[]
        for x in range(8):
            neighbors={i+j-x for i,j in G if x in (i,j)}
            for a in permutations(sorted(neighbors)):
                for b in permutations(sorted(set(range(8))-neighbors-{x})):
                    p=(x,)+a+b
                    inv=[p.index(i) for i in range(8)]
                    E=tuple(sorted(edge(inv[i],inv[j]) for i,j in G))
                    equiv.add(E)
                    if E==G:autos.append(p)
        require(G in equiv and equiv<=todo and len(equiv)*len(autos)==1152,"base action")
        reps[G]=(autos,len(equiv))
        todo-=equiv
    require(len(reps)==5,"base count")
    return reps


class Graph:
    def __init__(self,key,es,autos):
        self.key=key
        self.E=es
        self.autos=autos
        self.tree=[]
        V={0}
        while len(V)<8:
            a,b=next((a,b) if a in V else (b,a) for a,b in es if (a in V)!=(b in V))
            self.tree.append((a,b))
            V.add(b)
        self.free=[e for e in es if e not in {edge(*f) for f in self.tree}]
        require(len(self.free)==5,"cycle rank")

    def wires(self,code):
        require(len(code)==5,"wrong number of shifts")
        d=dict.fromkeys(self.tree,0)
        d.update(zip(self.free,code))
        d.update({(j,i):INV[h] for (i,j),h in list(d.items())})
        return d

    def edges(self,code=None):
        if code is None:return self.E
        d=self.wires(code)
        return tuple((3*a+k,3*b+P[d[a,b]][k]) for a,b in self.E for k in range(3))

    def images(self,code):
        d=self.wires(code)
        for p in self.autos:
            for h in range(6):
                u=[h]*8
                for a,b in self.tree:u[b]=M[u[a]][d[p[a],p[b]]]
                key=tuple(M[M[u[a]][d[p[a],p[b]]]][INV[u[b]]] for a,b in self.free)
                yield key,tuple(3*p[i]+P[u[i]][j] for i in range(8) for j in range(3))

    def classes(self):
        todo={k for k in product(range(6),repeat=5) if all(any(P[g][i]!=i for g in k) for i in range(3))}
        require(len(todo)==7682,"count")
        out={}
        while todo:
            code=min(todo)
            edges=set(self.edges(code))
            images=set()
            for z,q in self.images(code):
                if z in images:continue
                require(len(set(q))==24 and {edge(q[i],q[j]) for i,j in self.edges(z)}==edges,"bad orbit map")
                images.add(z)
            require(code in images and images<=todo,"overlap")
            todo-=images
            out[code]=len(images)
        for z in product(range(6),repeat=5):
            if all(any(P[g][i]!=i for g in z) for i in range(3)):continue
            require(not reach(24,self.edges(z)),"missed transitive assignment")
        return out


def bases():
    return [Graph(i,g,aut) for i,(g,(aut,v)) in enumerate(reduce_bases().items(),1)]


def elimination(edges,n):
    # At each step take an edge touching the fewest unfinished vertices after
    # the update. Tie-break by giving preference to closing a vertex.
    work=list(edges)
    degree=[0]*n
    todo=[]
    while work:
        def cost(f):
            a,b=f
            return ((degree[a]==0)+(degree[b]==0)-(degree[a]==2)-(degree[b]==2),
                    -max(degree[a],degree[b]),-min(degree[a],degree[b]),a,b)
        a,b=min(work,key=cost)
        work.remove((a,b))
        new=sum((1<<v) for v in (a,b) if degree[v]==0)
        end=sum((1<<v) for v in (a,b) if degree[v]==2)
        todo.append((a,b,new,end))
        degree[a]+=1
        degree[b]+=1
    require(all(x==3 for x in degree),"not cubic")
    return todo


def table(edges):
    """Count edge subsets by (size,odd-boundary size) with a frontier DP."""
    m=len(edges)
    n=m*2//3
    step=m+1
    tab={0:1}
    peak=1
    for a,b,new,end in elimination(edges,n):
        flip=(1<<a)|(1<<b)
        f={}
        for u,poly in tab.items():
            for t,y in [(0,u),(1,u^flip)]:
                k=y&~end
                shift=t+step*(y&end).bit_count()
                f[k]=f.get(k,0)+(poly<<(step*shift))
        tab=f
        peak=max(peak,len(tab))
    require(set(tab)=={0},"unfinished vertices")
    mask=(1<<step)-1
    rows=[]
    for j in range(n//2+1):
        row=[(tab[0]>>(step*(2*j*step+k)))&mask for k in range(j,m+1)]
        while len(row)>1 and row[-1]==0:row.pop()
        require(sum(row)==comb(n,2*j)*2**(m-n+1),"boundary total")
        rows.append(row)
    require(sum(map(sum,rows))==2**m and rows[1][0]==m,"subgraph total")
    return rows,peak


if __name__=='__main__':
    print("normalized connected bases",len(generate()))
    for G in bases():
        c=G.classes()
        a=table(G.edges())[0]
        print(G.key,G.E,"aut",len(G.autos),"orbits",len(c),"matching",[t[0] for t in a],flush=True)
