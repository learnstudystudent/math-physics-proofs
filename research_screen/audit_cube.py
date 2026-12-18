"""Independent checks of the covering classification and the exact signs.

Rebuild all graph isomorphisms explicitly. Recount by edge subsets, using
frontier parity and packed nonnegative coefficients. Verify the separated
polynomials directly in the transformed variable, with coarser root brackets.
"""
from itertools import permutations, product
from math import comb
from functools import lru_cache
import cube_covers as g
from check_constants import require

A=(150472076548,150472076549)
B=(139970640089,139970640090)
SCALE=10**12
W=(0,0,0,0,3)


def norm(x,y):
    return (min(x,y),max(x,y))


def connected(es):
    seen={0}
    while True:
        old=len(seen)
        for x,y in es:
            if x in seen or y in seen: seen.update((x,y))
        if len(seen)==old: return old==24


def all_assignments(reps):
    # Use explicit sheet-label maps, without permutation-product lookup tables.
    sheets=list(permutations(range(3)))
    found=set()
    for code,mult in reps.items():
        edges={norm(i,j) for i,j in g.edges(code)}
        known=set()
        neighbours={i:{y if x==i else x for x,y in edges if i in (x,y)} for i in range(24)}
        for perm in g.AUTOS:
            for lab in sheets:
                rel={k:perm[0]*3+lab[k] for k in range(3)}
                while len(rel)<24:
                    n=len(rel)
                    for a,b in g.TREE:
                        if 3*b in rel: a,b=b,a
                        if 3*a not in rel or 3*b in rel: continue
                        for k in range(3):
                            v,=[v for v in neighbours[rel[3*a+k]] if v//3==perm[b]]
                            rel[3*b+k]=v
                    require(n!=len(rel),"not a spanning tree")
                require(set(rel.values())==set(range(24)),"bijection")
                inv={v:k for k,v in rel.items()}
                def image(a,k,b):
                    w,=[v for v in neighbours[rel[3*a+k]] if v//3==perm[b]]
                    return inv[w]%3
                label=tuple(sheets.index(tuple(image(a,k,b) for k in range(3))) for a,b in g.FREE)
                if label in known:continue
                require({norm(rel[x],rel[y]) for x,y in g.edges(label)}==edges,"edge preservation")
                known.add(label)
        require(len(known)==mult and not found.intersection(known),"orbit size")
        found.update(known)
    for code in product(range(6),repeat=5):
        require(connected(g.edges(code))==(code in found),("reachability",code))
    print("PASS: all 7776 choices by connectivity, explicitly verified",len(found),"isomorphisms.")


def edge_table(key):
    n=8 if key is None else 24
    half=n//2
    m=n*3//2
    es=g.edges(key)
    bits=m+1
    step=m+1
    mask=(1<<bits)-1
    groups=[sum(1<<(b-half) for a,b in es if a==i) for i in range(half)]
    @lru_cache(None)
    def active(S):
        return 0 if S==0 else (groups[S.bit_length()-1]|active(S^(1<<(S.bit_length()-1))))
    whole=(1<<half)-1
    # Choose an elimination order minimizing maximum frontier size.
    best=[(0,()) for _ in range(1<<half)]
    for S in range(1,whole+1):
        r=(active(S)&active(whole^S)).bit_count()
        best[S]=min((max(best[S^(1<<a)][0],r),best[S^(1<<a)][1]+(a,))
                    for a in range(half) if S>>a&1)
    width,order=best[-1]
    tab={0:1}
    done=0
    for a in order:
        done|=1<<a
        keep=active(whole^done)
        subset=groups[a]
        choices=[]
        while True:
            k=subset.bit_count()
            choices.append((subset,k+(k%2)*step))
            if subset==0: break
            subset=(subset-1)&groups[a]
        out={}
        for old,count in tab.items():
            for t,j in choices:
                new=old^t
                parity=(new&~keep).bit_count()
                v=new&keep
                out[v]=out.get(v,0)+(count<<(bits*(j+step*parity)))
        tab=out
    require(set(tab)=={0},"open frontier")
    coefficients=tab[0]
    rows=[]
    for j in range(half+1):
        row=[coefficients>>(bits*(2*j*step+k))&mask for k in range(j,m+1)]
        while len(row)>1 and row[-1]==0:row.pop()
        rows.append(row)
    require(sum(map(sum,rows))==1<<m,"total subgraphs")
    return rows,width


def sign_test(a,base,special,separation=(5,17,50,50),ratio=(27,25),box_a=A,box_b=B):
    # Put u=z/(1+z) first. Homogenize d(R*u) separately for the two bounds.
    p,q=(1,1) if base else ratio
    t0,t1,t2,t3=[v*p**j*q**(3-j) for j,v in enumerate(separation)]
    coeff=[t0,3*t0+t1,3*t0+2*t1+t2,t0+t1+t2+t3]
    # Work only with integers, using the 12-place enclosure above.
    d=len(a)-1
    L,R=box_a if base else box_b
    if special:
        def eval_root(t):
            v=a[d][0]*(-1)**d
            for j in range(d-1,-1,-1):
                v=v*t+(-1)**j*a[j][0]*SCALE**(d-j)
            return v
        require(eval_root(L)>0>eval_root(R),"simple bracket")
        for i in range(d):
            require(sum(comb(d-j,i-j)*a[j][0]*(-(R if j%2 else L))**j*SCALE**(d-j)
                        for j in range(i+1))>0,"root is first")
    N=5*d
    def poly_mult(f,h):
        return [sum(f[i]*h[k-i] for i in range(max(k-len(h)+1,0),min(k+1,len(f))))
                for k in range(len(f)+len(h)-1)]
    basis=[]
    for j,row in enumerate(a):
        remain=N-3*(d-j)
        require(len(row)<=remain+1,"degree of numerator")
        f=[sum(comb(remain-i,h-i)*row[i] for i in range(min(h+1,len(row))))
           for h in range(remain+1)]
        for k in range(d-j):f=poly_mult(f,coeff)
        basis.append(f)
    total=0
    for i in (range(d+1) if base else [d]):
        sign=1 if base else -1
        lower=[0]*(N+1)
        for j in range(i+1):
            factor=sign*(-t0)**j*comb(d-j,i-j)*SCALE**(d-j)
            scale=factor*(L if factor>0 else R)**j
            for k,v in enumerate(basis[j]):
                lower[k]+=scale*v
        begin=int(special and i==d)
        require(min(lower[begin:])>0,"directly transformed inequality")
        total+=len(lower)-begin
    return total


def main():
    require(43*B[1]<40*A[0] and 25*A[1]<27*B[0],"bracket for anisotropy")
    reps=g.classes()
    all_assignments(reps)
    width=0
    n=0
    for key in [None]+list(reps):
        a,w=edge_table(key)
        require(g.polynomial(key)==a,("spin vs subgraph mismatch",key))
        width=max(w,width)
        n+=sign_test(a,key is None,key in (None,W))
    print("PASS: base +",len(reps),"cover polynomials by independent edge-subset enumeration.")
    print("Maximum frontier size",width,"bits.")
    require(n==4556,"number of inequalities")
    print("PASS:",n,"strict sign tests via direct rational substitution and a 12-place root grid.")


if __name__=="__main__":main()
