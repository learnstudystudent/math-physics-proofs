"""Alternate crossing check using unnormalized Bernstein coefficients.

Midpoint substitutions use binomial sums instead of de Casteljau. Derivative
nets are formed before normalization. Field signs use the standalone
rational substitution from switch_graph, starting with spin counts.
"""
from functools import lru_cache
from math import comb,factorial
from check_constants import require
from audit_cubic import spin
from audit_small import tree,edges,dyadic
from audit_switch import graph
from phase_exclusion import graph10,PARAMS
from phase_count import GRID,POWER
from switch_graph import before,cleared


@lru_cache(maxsize=10)
def matrix(n):
    # Substitution y -> y/2 multiplied by 2^n.
    return [[comb(n-i,k-i)<<(n-k) for i in range(k+1)] for k in range(n+1)]


def transpose(q):
    return list(zip(*q))


def halve(q,u):
    rows=q if u else transpose(q)
    M=matrix(len(rows[0])-1)
    def left(z):
        return [sum(a*b for a,b in zip(z,w)) for w in M]
    L=[left(z) for z in rows]
    R=[left(z[::-1])[::-1] for z in rows]
    return (L,R) if u else (transpose(L),transpose(R))


@lru_cache(maxsize=32)
def weights(n):
    return [factorial(i)*factorial(n-i) for i in range(n+1)]


def derivative(q,u):
    r=q if u else transpose(q)
    n=len(r[0])-1
    # After division by the Bernstein binomials and scaling by m! n!
    # for the original net, both coordinate derivatives have the same scale.
    V=[t*n*w*((i+1)*row[i+1]-(n-i)*row[i])
       for t,row in zip(weights(len(r)-1),r) for i,w in enumerate(weights(n-1))]
    return min(V),max(V)


def branch(R,k,leg=0,depth=0):
    if any(all(min(r)>0 for r in q) or all(max(r)<0 for r in q) for q in R):
        return 1,0,depth
    if k!=12 or leg:
        a,b,c=R
        F=derivative(a,False)
        G=derivative(b,False)
        if F[1]<0 and G[1]<0:
            sign=-1 if k==12 and leg<0 else 1
            neg=[sign*x*y for x in derivative(b,True) for y in derivative(c,False)]
            pos=[sign*x*y for x in G for y in derivative(c,True)]
            if min(pos)>max(neg):
                return 1,1,depth
    require(depth<26,"inconclusive derivative test")
    x,y=zip(*(halve(q,depth%2==0) for q in R))
    p=branch(x,k,leg or -1,depth+1)
    q=branch(y,k,leg or 1,depth+1)
    return p[0]+q[0],p[1]+q[1],max(p[2],q[2])


def solve(k):
    a,b,h,C=PARAMS[k]
    def init(word):
        t=tuple(map(int,word))
        if k==12:return spin(36,graph(t))[0]
        return spin(30,edges(*tree(10,graph10(k).E),t))[0]
    f,g=init(a),init(b)
    X,Y=dyadic(f,h,C),dyadic(g,h,C)
    require(max(Y[-1])<0,"field window")
    p=POWER[k]
    require(all(r[-p:]==t[-p:] for r,t in zip(X,Y)),"removed factor")
    D=[[x-y for x,y in zip(r[:-p],t[:-p])] for r,t in zip(X,Y)]
    tally=branch([X,Y,D],k)
    require(len(GRID[k])==1+(k==12),"brackets")
    for i,(u,l,r,flag) in enumerate(GRID[k]):
        require(flag==(-1 if k==12 and i==0 else 1),"orientation")
        if k==12:require(u+1<5*10**13 if i==0 else u>5*10**13,"location")
        for j,v in enumerate((l,r)):
            first,second=(f,g) if flag==1-2*j else (g,f)
            # cleared uses q^54; for degree 15 this only contributes an extra q^9.
            high=before(cleared(first,u+j,10**14),v,10**22)
            low=before(cleared(second,u+j,10**14),v,10**22)
            require(min(high)>0 and low[-1]<0,"separator")
    print("PASS",k,"cells, derivative tests, depth",*tally,"endpoints",2*len(GRID[k]),flush=True)


if __name__=="__main__":
    for k in PARAMS:solve(k)
    print("PASS: spin-side orientation and all ten endpoint tests.")
