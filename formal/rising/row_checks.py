"""Direct integer verification of the rising-binomial classification for sample rows."""
from __future__ import annotations
from math import comb
from argparse import ArgumentParser


def require(test,data):
    if not test:
        raise ArithmeticError(data)


def threshold(m):
    if m < 4:
        raise ValueError("threshold is only for m >= 4")
    return 23 if m==4 else 7 if m==5 else 5 if m==6 else 4 if m<=10 else 3


def row(n,m):
    return [comb(n+k,n)**m for k in range(n+1)]


def product(left,right):
    terms=[0]*(len(left)+len(right)-1)
    for i,x in enumerate(left):
        for j,y in enumerate(right):
            terms[i+j]+=x*y
    return terms


def difference(n,m):
    a,b,c=(row(k,m) for k in [n-1,n,n+1])
    return [x-y for x,y in zip(product(a,c),product(b,b))]


def quadratic(n,m):
    a,b,c=(row(k,m)[:3] for k in [n-1,n,n+1])
    return a[2]+a[1]*c[1]+c[2]-2*b[2]-b[1]**2


def bases(n):
    x=n+1
    return x*(x-1),(x+1)*(x+2),x*(x+1),2*(x*x-1),2*x*x


def seed(n,m):
    a,b,c,d,s=bases(n)
    t=(s-b)*b**m-(s-c)*c**m
    f=(s-b)*b**m+(s-a)*a**m-2*(s-c)*c**m
    u=a**m+b**m-2*c**m+d**m-s**m
    require(t>=0 and f>=0 and u<0,(n,m,t,f,u))
    require(u==quadratic(n,m)*2**m,(n,m,u))
    return t,f,-u


def main(nmax,mmax):
    sets=[]
    nc=0
    print("m, first failing centre, q^2 before, q^2 at failure")
    for m in range(mmax+1):
        first=None
        for n in range(1,nmax+1):
            vals=difference(n,m)
            nc+=len(vals)
            expected=m in (2,3) or (m>=4 and n<threshold(m))
            require(vals[0]==0 and len(vals)==2*n+1,(m,n))
            require((min(vals)>=0)==expected,(m,n,min(vals)))
            if expected:
                require(min(vals[1:])>0,(m,n,vals[1:]))
                if m>=4 and n>=3:sets.append((m,n))
            elif m==0:
                require(vals[n]==-1,(m,n,vals[n]))
            elif m==1:
                require(vals[n]==-comb(2*n-1,n),(m,n,vals[n]))
            else:
                require(vals[2]<0,(m,n,vals[2]))
            if min(vals)<0 and first is None: first=n
        if m>=4:
            require(first==threshold(m),(m,first))
            if m<=11:
                print(m,first,difference(first-1,m)[2],difference(first,m)[2])
    require(len(sets)==30,(len(sets),sets))
    print("Finite strict window: 30 pairs,",sum(2*n for m,n in sets),"strict coefficients.")
    xx=[seed(n,next(m for m in range(4,12) if n>=threshold(m))) for n in range(3,23)]
    print("20 seed triples, componentwise minima:",[min(v) for v in zip(*xx)])
    zz=0
    for m in range(4,65):
        for n in range(3,501):
            a,b,c,d,s=bases(n)
            value=a**m+b**m-2*c**m+d**m-s**m
            require((value<0)==(n>=threshold(m)),(m,n,value))
            zz+=1
    print("Scaled quadratic tests m=4..64 n=3..500:",zz)
    print("Direct coefficients:",nc,"centres 1..",nmax,"exponents 0..",mmax)
    print("PASS: strict supports, negative witnesses and transition thresholds.")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--rows",type=int,default=35)
    p.add_argument("--powers",type=int,default=15)
    opt=p.parse_args()
    if opt.rows<23 or opt.powers<11: p.error("Use at least 23 rows and 11 powers.")
    main(opt.rows,opt.powers)
