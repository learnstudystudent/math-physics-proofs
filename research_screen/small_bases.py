"""Unlabelled connected simple cubic bases on 4 through 10 vertices, with
all their connected 3-lifts. Exhaustive search. Uses no graph catalogues.
"""
from itertools import product,permutations,combinations
from math import factorial
from collections import Counter
from cubic_graphs import reach, edge, M, P, INV
from check_constants import require


def all_bases(n):
    # Fix the vertex-zero star to reduce the labelled enumeration.
    def grow(v,deg,es):
        if v==n:
            if not any(deg) and reach(n,es):yield tuple(es)
            return
        options=[k for k in range(v+1,n) if deg[k]]
        for choice in combinations(options,deg[v]):
            d=deg.copy()
            d[v]=0
            for w in choice:d[w]-=1
            if max(d[v+1:] or [0])>=max(1,n-v-1):continue
            yield from grow(v+1,d,es+[(v,w) for w in choice])
    return set(grow(1,[0,2,2,2]+[3]*(n-4),[(0,1),(0,2),(0,3)]))


def normalized_maps(n,G,automorphisms_only=False):
    for x in range(n):
        neighbors={i+j-x for i,j in G if x in (i,j)}
        for a in permutations(sorted(neighbors)):
            for b in permutations(sorted(set(range(n))-neighbors-{x})):
                p=(x,)+a+b
                if automorphisms_only:
                    if all(edge(p[i],p[j]) in G for i,j in G):yield p,G
                else:
                    inv=[0]*n
                    for v,k in enumerate(p):inv[k]=v
                    yield p,tuple(sorted(edge(inv[i],inv[j]) for i,j in G))


def catalog(n):
    todo=all_bases(n)
    counts=len(todo)
    ans=[]
    while todo:
        G=min(todo)
        equiv=set()
        autos=[]
        for p,H in normalized_maps(n,G):
            equiv.add(H)
            if H==G:autos.append(p)
        require(G in equiv and equiv<=todo and len(equiv)*len(autos)==n*6*factorial(n-4),"base orbit")
        todo-=equiv
        ans.append(Graph(len(ans)+1,G,autos))
    print("order",n,"rooted assignments",counts,"types",len(ans),flush=True)
    return ans


class Graph:
    def __init__(self,key,es,autos):
        self.n=2*len(es)//3
        self.key=key
        self.E=es
        self.autos=autos
        self.tree=[]
        V={0}
        while len(V)<self.n:
            a,b=next((a,b) if a in V else (b,a) for a,b in es if (a in V)!=(b in V))
            self.tree.append((a,b))
            V.add(b)
        self.free=[e for e in es if e not in {edge(*f) for f in self.tree}]
        require(len(self.free)==1+self.n//2,"cycle rank")

    def wires(self,code):
        require(len(code)==len(self.free),"wrong number of shifts")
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
                u=[h]*self.n
                for a,b in self.tree:u[b]=M[u[a]][d[p[a],p[b]]]
                key=tuple(M[M[u[a]][d[p[a],p[b]]]][INV[u[b]]] for a,b in self.free)
                yield key,tuple(3*p[i]+P[u[i]][j] for i in range(self.n) for j in range(3))

    def classes(self):
        b=len(self.free)
        seen=set()
        reps={}
        for k in product(range(6),repeat=b):
            if k in seen or any(all(P[g][i]==i for g in k) for i in range(3)):continue
            E=set(self.edges(k))
            copies=set()
            for h,f in self.images(k):
                if h in copies:continue
                require(len(set(f))==3*self.n and {edge(f[i],f[j]) for i,j in self.edges(h)}==E,
                        "isomorphism")
                copies.add(h)
            require(k in copies and not seen.intersection(copies),"overlapping orbits")
            reps[k]=len(copies)
            seen.update(copies)
        require(len(seen)==6**b-3*2**b+2,"labelled count")
        return reps

    def choose(self):
        trees=[T for T in combinations(self.E,self.n-1) if reach(self.n,T)]
        scores={e:sum(e in T for T in trees) for e in self.E}
        # If a bridge occurs, twisting it alone is disconnected.
        highest=max(v for v in scores.values() if v<len(trees))
        winners=[]
        for e in self.E:
            if scores[e]!=highest:continue
            v=[0]*self.n
            def wire(a,b):
                return 3 if e==(a,b) else 4 if e==(b,a) else 0
            for a,b in self.tree:v[b]=M[v[a]][wire(a,b)]
            code=tuple(M[M[v[a]][wire(a,b)]][INV[v[b]]] for a,b in self.free)
            winners.append((e,min(k for k,f in self.images(code))))
        require(len({k for e,k in winners})==1,"tie between orbits")
        return winners[0][1],winners[0][0],len(trees),highest,len(winners)


def word(u):return ''.join(map(str,u))


if __name__=="__main__":
    for n in (4,6,8,10):
        for g in catalog(n):
            w,e,t,h,c=g.choose()
            print(n,g.key,word(x for f in g.E for x in f),len(g.autos),word(w),word(e),t,h,c,flush=True)
