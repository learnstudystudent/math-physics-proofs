"""Exact rational checks for IsingFast and the sharp three-site theorem.

Only the two CLI formulas bypass enumeration. The caller supplies a threshold
that makes the subgraph connected for --fast. For --three, enter the three
effective pair weights (a missing edge has weight 1). Python 3.10+.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import argparse

from ising_check import certificate, coefficients, mass, require


def fast(n,t):
    t=Q(t)
    if n<2 or not 0<=t<1: raise ValueError("need n>=2 and 0<=t<1")
    return Q(n,(n//2)*(n-n//2))*((1-t)/(1+t))**(n-1)


def three(a,b,c):
    a,b,c=map(Q,(a,b,c))
    if not all(0<=x<=1 for x in (a,b,c)):
        raise ValueError("edge weights must be in [0,1]")
    s=a*b+b*c+c*a
    if s==3: return set()  # P=(1+z)^3, no distinct roots
    return {3-s,(3-s)*(1+s)}


def effective(E,i,j):
    return prod((Q(t) for u,v,t in E if (i,j) in ((u,v),(v,u))),start=Q(1))


def connected(n,E,t):
    # Independently test the cut characterization used in Lean.
    return all(any(x<=t and (((mask>>i)^(mask>>j))&1) for i,j,x in E)
               for mask in range(1,(1<<n)-1))


def fast_checks(n,E,t,B,M,co):
    N=(n//2)*(n-n//2)
    W=sum(co)
    c=(n-1)//2
    require(connected(n,E,t) and 0<=t<1,"connectivity")
    for r in range(2*n+3):
        require(2*(mass(co,r)-M)==(r-c)*(r+c+1-n)*W,"finite difference")
    require(2*M<=N*W<=2*N*(1+t)**(n-1),"mass and tree bounds")
    require(B>=n*(1-t)**(n-1),"slope")
    require(0<fast(n,t)<=B/M,"gap")


def trials():
    weights=[Q(k,8) for k in range(9)]
    pairs=[(0,1),(1,2),(2,0)]
    count=eligible=equal_count=0
    for triple in product(weights,repeat=3):
        E=[(i,j,x) for (i,j),x in zip(pairs,triple)]
        B,M,co=certificate(3,E,False)
        a,b,c=sorted(triple)
        s=a*b+b*c+c*a
        require(co==[1,s,s,1],"reciprocal cubic")
        ds=three(*triple)
        if ds:
            # The quadratic factor has real part (1-s)/2 at each root.
            x=(1-s)/2
            require(ds=={(x+1)**2+1-x*x,4*(1-x*x)},"chord calculation")
            require(min(ds)==3-s>0 and (B/M)**2<=min(ds),"exact gap")
        else: require(a==b==c==1,"triple root")
        count+=1
        if b==1: continue
        eligible+=1
        fast_checks(3,E,b,B,M,co)
        for t in weights[:-1]:
            if t<b: continue
            sharp=(1-t)*(3+t)
            require(min(ds)>=sharp,"sharp bound")
            equality=(a==b==t and (c==1 or t==0))
            require((sharp in ds)==equality,"characterization of equality")
            equal_count+=int(equality)
    require((count,eligible,equal_count)==(729,704,46),"grid count")
    for t in weights[:-1]+[Q(999,1000)]:
        E=[(0,1,t),(1,2,t)]
        require(connected(3,E,t) and min(three(t,t,1))==(1-t)*(3+t),"path attainment")
        require(sum(coefficients(3,E))==2*(1+t)**2,"path total")
        require(min(three(t,t,t))==3*(1-t*t),"equal weights")
    require(min(three(Q(1,2),Q(1,2),Q(1,2)))==Q(9,4),"half-weight triangle")
    require(min(three(Q(1,2),Q(1,2),1))==Q(7,4),"half-weight path")
    E=[(0,0,Q(1,9)),(1,0,Q(2,3)),(0,1,Q(3,4)),(2,1,Q(1,2)),(1,1,0)]
    p=[effective(E,i,j) for i,j in pairs]
    require(p==[Q(1,2),Q(1,2),1],"effective weights")
    require(coefficients(3,E)==[1,Q(5,4),Q(5,4),1] and min(three(*p))==Q(7,4),"parallel edges")
    require(not connected(3,E,Q(1,2)) and connected(3,E,Q(2,3)),"unmerged threshold")
    print("PASS: %d ordered triples, %d connected below 1, %d equality cases."%
          (count,eligible,equal_count))
    print("PASS: sharp paths, uniform triangles, one triple root, parallel edges and loops.")
    edges=list(combinations(range(4),2))
    graphs=0
    for mask in range(64):
        E=[(i,j,Q(k+1,k+2)) for k,(i,j) in enumerate(edges) if (mask>>k)&1]
        possible=[x for _,_,x in E if connected(4,E,x)]
        if not possible: continue
        fast_checks(4,E,min(possible),*certificate(4,E,False))
        graphs+=1
    require(graphs==38,"connected graph count")
    for n in range(2,9):
        for t in (Q(0),Q(1,2),Q(24,25)):
            E=[(i,i+1,t) for i in range(n-1)]
            B,M,co=certificate(n,E,False)
            fast_checks(n,E,t,B,M,co)
            require(sum(co)==2*(1+t)**(n-1),"tree saturation")
    print("PASS: closed bound on all 38 connected four-site graphs and 21 paths.")
    print("Three sites at threshold 1/2: general chord bound",fast(3,Q(1,2)),
          "sharp squared bound",Q(7,4),"triangle squared gap",Q(9,4))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    mode=cli.add_mutually_exclusive_group()
    mode.add_argument("--fast",nargs=2,metavar=("N","T"))
    mode.add_argument("--three",nargs=3,type=Q,metavar=("A","B","C"))
    opt=cli.parse_args()
    if opt.fast:
        n,t=opt.fast
        val=fast(int(n),Q(t))
        print("Assuming connectivity at the supplied threshold, chord length >=",val)
    elif opt.three:
        dists=sorted(three(*opt.three))
        if not dists: print("Triple root at -1. There is no distinct pair.")
        else:
            print("Distinct squared chord values:",*dists)
            print("Minimum squared chord:",dists[0])
    else: trials()
