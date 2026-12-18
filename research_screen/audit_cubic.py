"""Independent spin-side audit for all graphs and all coefficient bounds.

The compact JSON ledger is untrusted input. Check base completeness by
a degree recursion and explicit relabelings, reconstruct lifted edges,
verify orbit coverage, and recover every counting polynomial by summing
spin cuts instead of enumerating edge subsets. Uses Python 3.10+.
"""
import json
import sys
from math import comb
from functools import lru_cache
from itertools import combinations,permutations,product
from pathlib import Path
from audit_cube import sign_test
from check_constants import require

S=list(permutations(range(3)))
DATA=[
    ('00330',156705884249,149606464364,[5,16,40,50],(21,20)),
    ('00330',152749809899,144393868712,[3,10,27,30],(53,50)),
    ('00033',151329680786,142390499722,[5,17,50,50],(16,15)),
    ('00003',150472076548,139970640089,[5,17,50,50],(27,25)),
    ('00030',150019230304,139907347344,[5,17,50,50],(27,25)),
]


def norm(i,j): return (min(i,j),max(i,j))


def adjacency(n,edges):
    q=[0]*n
    for i,j in edges:
        require(0<=i<j<n and not (q[i]>>j)&1,"bad edge")
        q[i]|=1<<j
        q[j]|=1<<i
    require(all(v.bit_count()==3 for v in q),"valence")
    return q


def connected(n,edges):
    a=adjacency(n,edges)
    seen=0
    frontier=1
    while frontier:
        i=frontier.bit_length()-1
        seen|=1<<i
        frontier=(frontier|a[i])&~seen
    return seen==(1<<n)-1


def check_bases(data):
    def gen(T,uv):
        if not T:
            if connected(8,uv): yield tuple(sorted(uv))
            return
        x=min(T,key=lambda x:(-T[x],-x))
        for others in combinations(sorted(set(T)-{x}),T[x]):
            rest={y:k-(y in others) for y,k in T.items() if y!=x and k>(y in others)}
            yield from gen(rest,uv+[norm(x,y) for y in others])
    todo=set(gen({1:2,2:2,3:2,4:3,5:3,6:3,7:3},[(0,1),(0,2),(0,3)]))
    require(len(todo)==552,"completion count")
    autos={}
    for item in data:
        g=tuple(sorted(map(tuple,item['edges'])))
        permutations_g=[]
        images=set()
        for p in permutations(range(8)):
            h=tuple(sorted(norm(p[x],p[y]) for x,y in g))
            if h==g:permutations_g.append(p)
            if h[:3]==((0,1),(0,2),(0,3)): images.add(h)
        require(g in images and images<=todo,"base orbit partition")
        todo-=images
        autos[item['id']]=permutations_g
    require(not todo and len(autos)==len(data)==5,"incomplete base list")
    return autos


def lift(T,F,k):
    edges=[(3*i+t,3*j+t) for i,j in T for t in range(3)]
    edges.extend((3*i+t,3*j+S[z][t]) for z,(i,j) in zip(k,F) for t in range(3))
    return edges


def coverage(item,autos):
    T=list(map(tuple,item['tree']))
    F=list(map(tuple,item['free']))
    require(len(T)==7 and len(F)==5 and sorted(T+F)==list(map(tuple,item['edges'])),"tree edges")
    seen={0}
    for x,y in T:
        require(x in seen and y not in seen,"tree order")
        seen.add(y)
    actual={z for z in product(range(6),repeat=5) if connected(24,lift(T,F,z))}
    require(len(actual)==7682,"connectivity")
    for code,size,rows in item['covers']:
        X=lift(T,F,code)
        d={}
        for x,y in X:
            d[x,y//3]=y
            d[y,x//3]=x
        found=set()
        for p in autos:
            for names in S:
                # Local index i of the new graph maps to name[i] in the given representative.
                f={i:3*p[0]+t for i,t in enumerate(names)}
                for x,y in T:
                    for k in range(3):f[3*y+k]=d[f[3*x+k],p[y]]
                inv={v:k for k,v in f.items()}
                require(len(inv)==24,"sheet labels")
                code2=tuple(S.index(tuple(inv[d[f[3*x+k],p[y]]]%3 for k in range(3))) for x,y in F)
                if code2 not in found:
                    require({norm(f[x],f[y]) for x,y in lift(T,F,code2)}==set(X),"lift map")
                    found.add(code2)
        require(tuple(code) in found and len(found)==size and found<=actual,"orbit partition")
        actual-=found
    require(not actual,"missing wiring")


@lru_cache(None)
def change(n,k):
    row=[1]
    for s in [1]*(n-k)+[-1]*k:
        v=[0]*(len(row)+1)
        for j,t in enumerate(row):
            v[j]+=t
            v[j+1]+=s*t
        row=v
    return row


def spin(n,edges):
    # Tabulate cuts by number of negative spins and disagreeing edges.
    adj=adjacency(n,edges)
    m=len(edges)
    bits=n+1
    stride=m+1
    count={0:1}
    left=(1<<n)-1
    retain=0
    peak=1
    while left:
        def key(i):
            keeps=sum(1<<k for k in range(n) if adj[k]&(left^(1<<i)))
            return ((keeps & (~left | 1<<i)).bit_count(),(adj[i]&left).bit_count(),i)
        v=min((i for i in range(n) if (left>>i)&1),key=key)
        earlier=adj[v]&~left
        require(earlier&retain==earlier,"missing spin")
        left^=1<<v
        retain=sum(1<<k for k in range(n) if adj[k]&left)
        out={}
        for old,val in count.items():
            different=(old&earlier).bit_count()
            positive=old&retain
            negative=(old|1<<v)&retain
            out[positive]=out.get(positive,0)+(val<<(bits*different))
            out[negative]=out.get(negative,0)+(val<<(bits*(stride+earlier.bit_count()-different)))
        count=out
        peak=max(peak,len(out))
    require(set(count)=={0},"unresolved spin")
    N=count[0]
    raw=[[(N>>(bits*(i*stride+k)))&((1<<bits)-1) for k in range(m+1)] for i in range(n+1)]
    require(all(sum(x)==comb(n,i) and x==raw[n-i] for i,x in enumerate(raw)),"cut sums")
    F=[[0]*(n//2+1) for _ in range(m+1)]
    for i,row in enumerate(raw):
        for b,v in enumerate(row):
            if v:
                for j,h in enumerate(change(n,i)[::2]):F[b][j]+=h*v
    rows=[]
    for j in range(n//2+1):
        u=[0]*(m+1)
        for b,t in enumerate(F):
            if t[j]:
                for k,h in enumerate(change(m,b)):u[k]+=h*t[j]
        require(all(h>=0 and h%2**n==0 for h in u) and not any(u[:j]),"spin inversion")
        r=[h//2**n for h in u[j:]]
        while len(r)>1 and r[-1]==0:r.pop()
        rows.append(r)
    return rows,peak


def test(path):
    data=json.loads(Path(path).read_text(encoding="ascii"))
    require([x['id'] for x in data]==list(range(1,6)),"base numbering")
    aut=check_bases(data)
    peak=0
    total=cases=0
    for item,(word,a,b,C,ratio) in zip(data,DATA):
        k=item['id']
        coverage(item,aut[k])
        A,B=(a,a+1),(b,b+1)
        p,q=ratio
        require(1047*B[1]<1000*A[0] and q*A[1]<p*B[0],"anisotropic comparison")
        if k==4: require(43*B[1]<40*A[0],"cube interval")
        f,width=spin(8,item['edges'])
        require(f==item['base'],"base coefficients")
        total+=sign_test(f,True,True,C,ratio,A,B)
        found=0
        for code,size,tab in item['covers']:
            sp,width=spin(24,lift(item['tree'],item['free'],code))
            require(sp==tab,("direct spin comparison",k,code))
            extremal=(code==list(map(int,word)))
            found+=int(extremal)
            total+=sign_test(sp,False,extremal,C,ratio,A,B)
            peak=max(peak,width)
            cases+=1
        require(found==1,"missing equality at zero")
        print("PASS: G",k,"connected assignments 7682, classes",len(item['covers']),"maximum state count",peak,flush=True)
    require(cases==999 and total==61454,"incorrect totals")
    print("PASS: all 1004 spin polynomials, 38410 connected assignments, 61454 transformed inequalities.")


if __name__=="__main__":
    test(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("cubic_ledger.json"))
