"""Unique extremal connected three-lift of each of five cubic bases for
every fixed positive uniform coupling. Rebuild from graph definitions.
Uses the same five separating cubics as the bound, with rational cutoffs.
"""
from itertools import zip_longest
from math import comb
from prove_cubic import INPUT
from cubic_graphs import bases, table
from cube_bound import dpower,product,transform
from check_constants import require

UPPER=[150,145,143,140,140]


def homogeneous(rows,h,D,N):
    # x = h/1000 * D[0]/D(u) * y/(1+y),  u=z/(1+z)
    # common factor (1000D)^12 * (1+y)^12 * (1+z)^N
    matrix=[[0]*(N+1) for _ in range(13)]
    for j,row in enumerate(rows):
        col=transform(product(row,dpower(12-j,D)),N)
        factor=(-D[0]*h)**j*1000**(12-j)
        for i in range(j,13):
            v=comb(12-j,i-j)*factor
            matrix[i]=[a+v*b for a,b in zip(matrix[i],col)]
    return matrix


def compare(G):
    _,_,pattern,C,p,q,n=INPUT[G.key-1]
    h=UPPER[G.key-1]
    D=[x*p**j*q**(3-j) for j,x in enumerate(C)]
    special=tuple(map(int,pattern))
    reps=G.classes()
    require(len(reps)==n and special in reps,"graph labels")
    W=table(G.edges(special))[0]
    positive=zero=trials=0
    anchor=homogeneous(W,h,D,60)
    require(all(v<0 for v in anchor[12]),"witness sign at rational cutoff")
    for k in reps:
        if k==special:continue
        A=table(G.edges(k))[0]
        gap=[[v-w for v,w in zip_longest(a,b,fillvalue=0)] for a,b in zip(W,A)]
        m=homogeneous(gap,h,D,64)
        # Correction (1-u)^4 is (1+z)^(-4), hence the anchor
        # contributes its degree-60 numerator without another factor.
        bounds=[100*v+(base[j] if j<=60 else 0)
                for row,base in zip(m,anchor) for j,v in enumerate(row)]
        require(len(bounds)==13*65 and min(bounds)>=0 and bounds[0]>0,(G.key,k,"comparison"))
        positive+=sum(v>0 for v in bounds)
        zero+=bounds.count(0)
        trials+=1
    print("G",G.key,"unique pattern",pattern,"upper numerator",h,"comparisons",trials,
          "positive",positive,"zero",zero,flush=True)
    return trials,positive,zero


def main():
    rows=[compare(g) for g in bases()]
    n,t,z=map(sum,zip(*rows))
    require(n==994 and t+z==994*13*65,"total")
    print("PASS: 305 strict anchor coefficients,",n,"strict comparisons;",
          t+z,"joint coefficients =",t,"positive +",z,"zero.")
    print("Conclusion applies at every 0 < tanh(J) < 1.")


if __name__=="__main__": main()
