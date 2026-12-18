"""Independent spin-side audit of the temperature classification on 4, 6, 10
vertices, including explicit graph rechecking and the sharp comparison.
Uses the proposed, untrusted base list from catalog.txt, not the edge tables.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations,permutations,product
from math import comb,factorial,isqrt
from pathlib import Path
from audit_cubic import connected,norm,spin,S
from check_constants import require
from small_bounds import PARAM,SPECIAL
from small_proof import SWITCH,cutoff
from audit_cube import sign_test,SCALE

def list_candidates(n):
    # Complete the vertices in a different order. Each edge is decided once.
    def extend(T,uv):
        if not T:
            if connected(n,uv):yield tuple(sorted(uv))
            return
        if max(T.values())>=len(T):return
        x=max(T,key=lambda y:(T[y],y))
        for partners in combinations(sorted(set(T)-{x}),T[x]):
            other={y:k-(y in partners) for y,k in T.items() if y!=x and k>(y in partners)}
            yield from extend(other,uv+[norm(x,y) for y in partners])
    return set(extend({i:(2 if i<=3 else 3) for i in range(1,n)},[(0,1),(0,2),(0,3)]))


def parse():
    lines=Path(__file__).with_name('catalog.txt').read_text(encoding="utf-8-sig").splitlines()
    for n in (4,6,10):
        todo=list_candidates(n)
        require(len(todo)=={4:1,6:7,10:132930}[n],"base count")
        expected=0
        for row in lines:
            if not row.startswith(str(n)+" "):continue
            a,k,w,order,target,e,trees,mx,count=row.split()
            expected+=1
            es=tuple((int(w[j]),int(w[j+1])) for j in range(0,len(w),2))
            require(es==min(todo) and int(k)==expected,"lexicographic numbering")
            images=set()
            aut=[]
            for i in range(n):
                neighbors={x+y-i for x,y in es if i in (x,y)}
                for L in permutations((1,2,3)):
                    for R in permutations(range(4,n)):
                        p={i:0,**dict(zip(sorted(neighbors),L)),
                           **dict(zip(sorted(set(range(n))-neighbors-{i}),R))}
                        im=tuple(sorted(norm(p[x],p[y]) for x,y in es))
                        images.add(im)
                        if im==es:aut.append([p[j] for j in range(n)])
            require(images<=todo and len(aut)==int(order) and len(aut)*len(images)==n*6*factorial(n-4),"base orbit")
            todo-=images
            yield n,int(k),es,target,aut
        require(not todo and expected=={4:1,6:2,10:19}[n],"all bases")


def tree(n,es):
    V={0}
    T=[]
    while len(V)<n:
        a,b=min((a,b) for a,b in es if (a in V)!=(b in V))
        if b in V:a,b=b,a
        T.append((a,b))
        V.add(b)
    return T,[e for e in es if e not in {norm(x,y) for x,y in T}]


def edges(T,F,k):
    return sorted([norm(3*i+t,3*j+t) for i,j in T for t in range(3)]+
                  [(3*i+t,3*j+S[z][t]) for (i,j),z in zip(F,k) for t in range(3)])


def rep_list(n,es,aut):
    T,F=tree(n,es)
    active={key for key in product(range(6),repeat=len(F)) if connected(3*n,edges(T,F,key))}
    require(len(active)==6**len(F)-3*2**len(F)+2,"transitivity")
    for k in sorted(active):
        if k not in active:continue
        X=edges(T,F,k)
        link={}
        for i,j in X:link[i,j//3]=j;link[j,i//3]=i
        seen=set()
        for p in aut:
            for names in S:
                f=[0]*(3*n)
                for i in range(3):f[i]=3*p[0]+names[i]
                for a,b in T:
                    for j in range(3):f[3*b+j]=link[f[3*a+j],p[b]]
                inv={v:z for z,v in enumerate(f)}
                require(len(inv)==3*n,"bijection")
                code=tuple(S.index(tuple(inv[link[f[3*a+j],p[b]]]%3 for j in range(3))) for a,b in F)
                if code in seen:continue
                require(sorted(norm(f[x],f[y]) for x,y in edges(T,F,code))==X,"edge map")
                seen.add(code)
        require(k in seen and seen<=active,"partition")
        active-=seen
        yield ''.join(map(str,k)),X
    require(not active,"missing assignment")


def roots(poly,left):
    d=len(poly)-1
    def at(x):
        return sum((-x)**j*t[0]*SCALE**(d-j) for j,t in enumerate(poly))
    a,b=left*SCALE//1000,(left+1)*SCALE//1000
    while b-a>1:
        u=(a+b)//2
        if at(u)>0:a=u
        else:b=u
    require(at(a)>0>at(b),"12-place endpoints")
    return a,b


def mul(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,v in enumerate(f):
        for j,t in enumerate(g):h[i+j]+=v*t
    return h


@lru_cache(maxsize=400)
def power(f,k):
    if not k:return [1]
    return mul(power(f,k-1),f)


@lru_cache(maxsize=96)
def triangle(n):
    return [[comb(n-i,k-i) for i in range(k+1)] for k in range(n+1)]


def dyadic(row,h,C):
    # Clear u first, then x, with a separate product for each homogeneous term.
    d=len(row)-1
    a,b,c,f=C
    D=(a,3*a+b,3*a+2*b+c,a+b+c+f)
    columns=[]
    for j,q in enumerate(row):
        N=5*d-3*(d-j)
        require(len(q)<=N+1,"degree in u")
        converted=[sum(x*y for x,y in zip(q,L)) for L in triangle(N)]
        A=mul(converted,power(D,d-j))
        v=(-h*a)**j*100000**(d-j)
        columns.append([v*x for x in A])
    return [[sum(x*y for x,y in zip(t,q)) for q in zip(*columns)] for t in triangle(d)]


def evaluate(f,p,q,s):
    d=len(f)-1
    a=[]
    for j,v in enumerate(f):
        # Horner evaluation in u.
        z=0
        for k in reversed(range(len(v))):z=z*p+v[k]*q**(3*d-k)
        a.append(z*(-s)**j*1000000**(d-j))
    return [sum(x*y for x,y in zip(a,r)) for r in triangle(d)]


def review(data):
    n,k,base,word,aut=data
    T,F=tree(n,base)
    a0,b0,p,*C=PARAM[{4:0,6:1,10:3}[n]+k-1]
    switching=n==10 and k in SWITCH
    weak=SWITCH[k][0][3] if switching else word
    W=spin(3*n,edges(T,F,tuple(map(int,weak))))[0]
    G=spin(n,base)[0]
    A,B=roots(G,a0),roots(W,b0)
    require(1032*B[1]<1000*A[0] and 1000*A[1]<p*B[0],"anisotropy")
    sign_test(G,True,True,C,(p,1000),A,B)
    sign_test(W,False,True,C,(p,1000),A,B)
    if not switching:
        h,C1=cutoff(n,k)
        W1=dyadic(W,h,C1)
        require(max(W1[-1])<0,"upper endpoint")
    good=zero=seen=alt=0
    classes=set()
    for key,es in rep_list(n,base,aut):
        classes.add(key)
        V=spin(3*n,es)[0]
        if switching:
            for r,q,s,z in SWITCH[k]:
                check=evaluate(V,r,q,s)
                require(min(check)>0 if key==z else check[-1]<0,"temperature comparison")
            if key!=weak:
                try:sign_test(V,False,False,C,(p,1000),A,B)
                except ArithmeticError:
                    if k!=1:raise
                    smaller=(24*B[0]//25,24*B[1]//25+1)
                    sign_test(V,False,False,SPECIAL,(p,1000),A,smaller)
                    alt+=1
        elif key!=word:
            V1=dyadic(V,h,C1)
            for i,(r,t) in enumerate(zip(W1,V1)):
                z=mul([x-y for x,y in zip(r,t)],[100,400,600,400,100])
                b=[x+y for x,y in zip(z,r+[0]*4)]
                require(min(b)>=0 and (i!=0 or b[0]>0),"temperature independent")
                good+=sum(x>0 for x in b);zero+=b.count(0)
    require(weak in classes,"weak extremal class")
    if switching:require(all(x[-1] in classes for x in SWITCH[k]),"missing winner")
    return n,k,len(classes),weak,good,zero,alt


def run(workers):
    graphs=list(parse())
    count=good=zero=0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for r in pool.map(review,graphs):
            print(*r,flush=True)
            count+=r[2];good+=r[4];zero+=r[5]
    require((count,good,zero)==(29046,34030775,874040),"audit totals")
    print("PASS: 4, 6, 10 vertex connected simple cubic bases by independent spin expansion.")


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--workers",type=int,default=4)
    run(cli.parse_args().workers)
