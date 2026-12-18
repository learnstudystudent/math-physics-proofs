"""Cubic graph Q3. Enumerate three-sheeted covers up to relabeling.
Compute exact field polynomials by two independent changes of basis.
No algebra system and no graph libraries are required.
"""
from itertools import permutations,product
from functools import lru_cache
from collections import Counter,defaultdict
from math import comb
from check_constants import require

# Q3 = K4,4 minus one perfect matching, numbered from 0.
# A wire (a,b) maps the fibre of left a bijectively to that of right b+4.
S=list(permutations(range(3)))
M=[[S.index(tuple(q[i] for i in p)) for q in S] for p in S]  # p followed by q
INV=[r.index(0) for r in M]
E=[(a,b+4) for a in range(4) for b in range(4) if a!=b]
TREE=[(0,5),(0,6),(0,7),(2,5),(3,5),(1,6),(1,4)]
FREE=[e for e in E if e not in TREE]
AUTOS=[tuple([v+4*j for j in (h,1-h) for v in p])
       for p in permutations(range(4)) for h in (0,1)]
TRIV=(0,)*len(FREE)


def wires(code):
    d=dict.fromkeys(TREE,0)
    d.update(zip(FREE,code))
    return d


def connected(code):
    return all(any(S[g][i]!=i for g in code) for i in range(3))


def orbit(code):
    # Reindex base vertices by paired permutations and bipartition exchange.
    # Straighten each tree edge by transport of the local sheet names.
    d=wires(code)
    d.update({(j,i):INV[g] for (i,j),g in list(d.items())})
    images=set()
    for p in AUTOS:
        u=[0]*8
        for i,j in TREE:
            a,b=(i,j) if i==0 or j==4 else (j,i)
            u[b]=M[u[a]][d[p[a],p[b]]]
        key=tuple(M[M[u[a]][d[p[a],p[b]]]][INV[u[b]]] for a,b in FREE)
        for h in range(6):
            images.add(tuple(M[M[h][v]][INV[h]] for v in key))
    return images


def classes():
    require(len(E)==12 and len(FREE)==5 and len(AUTOS)==48,"cube")
    todo={k for k in product(range(6),repeat=5) if connected(k)}
    require(len(todo)==7682,"transitivity count")
    result={}
    while todo:
        k=min(todo)
        ok=orbit(k)
        require(k in ok and ok<=todo,"disjoint connected orbit")
        result[k]=len(ok)
        todo-=ok
    require(sum(result.values())==7682,"missing orbit")
    return result


def edges(code=None):
    if code is None:
        return E
    return [(3*a+i,3*b+S[g][i]) for (a,b),g in wires(code).items() for i in range(3)]


@lru_cache(None)
def star_terms(hist):
    # For each right spin with k minus neighbours, choose its sign.
    # Add (number of minuses, number of cut edges).
    d={(0,0):1}
    for k,mult in enumerate(hist):
        for _ in range(mult):
            f=defaultdict(int)
            for (a,b),coef in d.items():
                f[a,b+k]+=coef
                f[a+1,b+3-k]+=coef
            d=f
    return dict(d)


def configurations(code=None):
    es=edges(code)
    half=4 if code is None else 12
    masks=[sum(1<<a for a,b in es if b==i) for i in range(half,2*half)]
    require(len(es)==3*half and all(m.bit_count()==3 for m in masks),"right incidence")
    require(all(sum(a==i for a,b in es)==3 for i in range(half)),"left incidence")
    data=Counter()
    for x in range(1<<half):
        h=[0]*4
        for mask in masks:
            h[(mask&x).bit_count()]+=1
        data[x.bit_count(),tuple(h)]+=1
    counts=Counter()
    for (n,hist),freq in data.items():
        for (k,m),v in star_terms(hist).items():
            counts[n+k,m]+=freq*v
    require(sum(counts.values())==2**(2*half),"total weight")
    for (k,b),v in counts.items():
        require(counts[2*half-k,b]==v,"spin complement")
    return counts


@lru_cache(None)
def kraw(n,r):
    # [z^j] (1+z)^(n-r)(1-z)^r
    return [sum((-1)**i*comb(r,i)*comb(n-r,j-i) for i in range(j+1))
            for j in range(n+1)]


def polynomial(code=None):
    """P(u,x) for u=tanh J, x=u*tan(theta)^2.

    Return positive coefficients in a[j][k] for (-x)^j u^k.
    """
    n=8 if code is None else 24
    m=3*n//2
    counts=configurations(code)
    table=[[0]*(n//2+1) for b in range(m+1)]
    for (d,b),cnt in counts.items():
        for j,h in enumerate(kraw(n,d)[::2]):
            table[b][j]+=h*cnt
    a=[[0]*(m+1) for j in range(n//2+1)]
    for j,row in enumerate(a):
        for b,L in enumerate(table):
            if L[j]:
                for k,v in enumerate(kraw(m,b)):
                    row[k]+=L[j]*v
        require(all(h>=0 and h%(2**n)==0 for h in row) and not any(row[:j]),"graphical expansion")
        a[j]=[h>>n for h in row[j:]]
        while len(a[j])>1 and a[j][-1]==0:
            a[j].pop()
        require(sum(a[j])==comb(n,2*j)*2**(m-n+1),"boundary subsets at u=1")
    require(sum(map(sum,a))==2**m and a[1][0]==m,"edge count")
    return a


if __name__=='__main__':
    print("tree",TREE,"free",FREE)
    cl=classes()
    print("connected",sum(cl.values()),"classes",len(cl),"cyclic orbits",
          sum(all(g in (0,3,4) for g in k) for k in cl))
    print("base",polynomial())
    polys=[polynomial(code) for code in cl]
    print("distinct polynomials",len(set(map(str,polys))))
