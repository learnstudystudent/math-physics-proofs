"""Exact rational experiments for ferromagnetic Ising models on finite graphs.

Standard library only. Vertex labels are 0,...,n-1. Edge parameters are
fractions in [0,1]. Enumeration and the subset DP are exponential in n.
All distances below are lower bounds on chord length, not angular estimates.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, combinations, product
from math import prod
import argparse


def require(ok, message):
    if not ok: raise ArithmeticError(message)


def edges(n,E):
    out=[]
    for i,j,t in E:
        t=Q(t)
        if not (0<=i<n and 0<=j<n and 0<=t<=1): raise ValueError("invalid edge")
        if i!=j: out.append((i,j,t))
    return out


def cut(s,E):
    return prod((t for i,j,t in E if ((s>>i)^(s>>j))&1),start=Q(1))


def coefficients(n,E):
    co=[Q(0)]*(n+1)
    for s in range(1<<n):
        co[s.bit_count()]+=cut(s,E)
    require(co[0]==co[-1]==1 and co==co[::-1],"spin reversal")
    return co


def mass(co,c):
    return sum(v*Q((i-c)*(i-c-1),2) for i,v in enumerate(co))


def make_bounder(n,E,r=None,sign=-1):
    """DP for all pinned subsets. With sign +1 take the minimum upper bound."""
    E=edges(n,E)
    r=(Q(1),)*n if r is None else tuple(map(Q,r))
    if len(r)!=n or not all(0<=x<=1 for x in r) or sign not in (-1,1):
        raise ValueError("invalid radii or sign")
    nb=[[] for i in range(n)]
    for i,j,t in E:
        nb[i].append((j,t))
        nb[j].append((i,t))

    def step(s,i):
        return 1+sign*r[i]*prod((t for j,t in nb[i] if s>>j&1),start=Q(1))

    def direct(s,order):
        x=Q(1)
        for i in order:
            if (s>>i)&1: raise ValueError("repeated vertex")
            x*=step(s,i)
            s|=1<<i
        if s+1!=1<<n: raise ValueError("incomplete order")
        return x

    @lru_cache(None)
    def dp(s):
        if s+1==1<<n: return Q(1),()
        choices=[]
        for i in range(n):
            if (s>>i)&1: continue
            tail,order=dp(s|(1<<i))
            choices.append((step(s,i)*tail,(i,)+order))
        return (max if sign<0 else min)(choices,key=lambda p:p[0])
    return dp,direct


def certificate(n,E,verbose=True):
    if n<2: raise ValueError("a pair requires at least two sites")
    E=edges(n,E)
    co=coefficients(n,E)
    c=(n-1)//2
    M=mass(co,c)
    require(M==min(mass(co,k) for k in range(n+1)) and M>0,"center")
    dp,run=make_bounder(n,E)
    rows=[dp(1<<i) for i in range(n)]
    for i,(lb,order) in enumerate(rows):
        require(run(1<<i,order)==lb,"invalid order")
    B=sum(v for v,_ in rows)
    if verbose:
        print("coefficients"," ".join(map(str,co)))
        print("center",c,"mass",M,"uncentered mass",mass(co,0))
        for i,(v,L) in enumerate(rows): print("site",i,"bound",v,"order",L)
        print("slope lower bound",B,"gap certificate",B/M,"decimal %.10g"%float(B/M))
        if not B: print("This certificate gives no positive separation for this graph.")
    return B,M,co


def mul(a,b):
    x,y=a
    u,v=b
    return (x*u-y*v,x*v+y*u)


def direct_norm(n,E,z):
    a,b=Q(0),Q(0)
    for spins in product((0,1),repeat=n):
        w=(Q(1),Q(0))
        for i,j,t in E:
            if spins[i]!=spins[j]: w=mul(w,(Q(t),Q(0)))
        for i,bit in enumerate(spins):
            if bit: w=mul(w,z[i])
        a+=w[0]
        b+=w[1]
    return a*a+b*b


def self_test():
    tri=[(0,1,Q(1,2)),(1,2,Q(1,2)),(0,2,Q(1,2))]
    print("Triangle, t=1/2")
    B,M,co=certificate(3,tri)
    require((B,M,co)==(Q(9,8),2,[1,Q(3,4),Q(3,4),1]),"triangle")
    require(B/M==Q(9,16),"gap")
    b,m,c=certificate(2,[(0,1,0)],False)
    require((b,m,c)==(2,1,[1,0,1]),"locked pair")
    b,m,c=certificate(2,[(0,1,1)],False)
    require((b,m,c)==(0,1,[1,2,1]),"free pair")
    ex=[(0,1,Q(1,3)),(1,2,Q(2,3)),(2,3,Q(1,5)),(3,0,Q(1,4)),
        (0,2,Q(1,2)),(1,1,Q(1,7)),(0,2,Q(1,3))]
    print("Weighted graph with a loop and parallel edges")
    certificate(4,ex)
    # Exhaust all labelled graphs with four vertices, and independently
    # compare the DP at every root to all orders.
    pairs=list(combinations(range(4),2))
    total=checks=0
    for mask in range(1<<len(pairs)):
        E=[(i,j,Q(k+1,k+2)) for k,(i,j) in enumerate(pairs) if mask>>k&1]
        certificate(4,E,False)
        dp,run=make_bounder(4,E)
        for i in range(4):
            best=max(run(1<<i,L) for L in permutations([j for j in range(4) if j!=i]))
            require(dp(1<<i)[0]==best,"subset DP")
            total+=1
        for r in ([Q(1,2),Q(2,3),Q(3,4),Q(4,5)],[Q(1,2),Q(1),Q(1),Q(1)]):
            low,order=make_bounder(4,E,r)[0](0)
            high,_=make_bounder(4,E,r,1)[0](0)
            require(low>=prod(1-u for u in r),"interaction-free comparison")
            unit=[(1,0),(-1,0),(0,1),(Q(3,5),Q(-4,5))]
            for a in range(4):
                zs=[(x*unit[(a+i)%4][0],x*unit[(a+i)%4][1]) for i,x in enumerate(r)]
                val=direct_norm(4,E,zs)
                require(low**2<=val<=high**2,"enclosure")
                checks+=1
    print("PASS: 64 graphs, %d exact DP comparisons, %d complex enclosures."%(total,checks))
    print("PASS: triangle, locked and free pair, nonuniform multigraph.")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n",type=int,help="number of vertices (small graphs only)")
    cli.add_argument("--edge",nargs=3,action="append",metavar=("I","J","T"),
                     help="e.g. --edge 0 1 1/2 (may repeat)")
    opt=cli.parse_args()
    if opt.n is None:
        if opt.edge: cli.error("--edge needs --n")
        self_test()
    else:
        certificate(opt.n,[(int(i),int(j),Q(t)) for i,j,t in opt.edge or []])
