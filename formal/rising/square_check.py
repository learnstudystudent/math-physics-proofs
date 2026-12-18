"""Exact sign certificate for the square rising-binomial family. No dependencies.

The arguments H,N,D in raw() are 2h,2n,2d. The integer expressions returned
are 512 E and 2048 G respectively. Variables used for E and G are independent.
The two shifts in certify() establish nonnegativity for the whole quadrant.
"""
from math import comb, gcd
from collections import defaultdict


class Poly(dict):
    """Sparse integer polynomials in X,Y,Z."""
    def __init__(self, a=0):
        if isinstance(a,int):
            a={(0,0,0):a}
        super().__init__((i,c) for i,c in a.items() if c)

    def __add__(self, other):
        p=self.copy()
        for e,r in Poly(other).items(): p[e]=p.get(e,0)+r
        return Poly(p)

    __radd__=__add__

    def __neg__(self):
        return Poly({e:-r for e,r in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        p=defaultdict(int)
        q=Poly(other)
        for (i,j,k),a in self.items():
            for (r,s,t),b in q.items(): p[i+r,j+s,k+t]+=a*b
        return Poly(p)

    __rmul__=__mul__

    def __pow__(self,r):
        if not isinstance(r,int) or r<0: raise ValueError("exponent")
        p=Poly(1)
        for _ in range(r): p=p*self
        return p

    def divide(self,d):
        if any(v%d for v in self.values()): raise ArithmeticError("not integral")
        return Poly({e:v//d for e,v in self.items()})


X,Y,Z=(Poly({e:1}) for e in ((1,0,0),(0,1,0),(0,0,1)))


def raw(H,N,D,edge):
    A=H+N
    T=(N+2)*A+N*(A+2)
    P=108*H*N**3
    def F(t):
        return T*t*(108*N**3+H**2+12*H*(t*t-4)-(t*t-4)**2)
    def f(x):
        return (x*(x+2))**2
    if edge:
        u=P*(N*N*f(2*N)-2*(N+2)**2*(4*N*H)**2)
        v=(2*N*H)**2*F(2*(N-H)-2)
        return (2*H-2)**2*(u-v)+P*N**4*(4*(2*N+2)*(2*H-N))**2
    g=N*N*(f(A+D)+f(A-D))-2*(N+2)**2*(A*A-D*D)**2
    return P*g+((A+D)*(H-D))**2*F(2*D+2)-((A-D)*(H+D))**2*F(2*D-2)


def polynomials():
    # Smaller integral tables. The first is 4 E, the second is G.
    first=raw(2*X+2*Z+1,2*X+2*Y+4*Z+2,2*Z+1,False).divide(128)
    second=raw(2*X+2*Y+1,2*X+4*Y+2,0,True).divide(2048)
    return first,second


# For the homogeneous block C(U,V) split at b*U=a*V.
EDGE_CUTS={13:(1,1),14:(1,2),15:(1,4),16:(2,7),17:(9,28),
           18:(2,5),19:(2,5),20:(1,2),21:(1,2)}


def shifted(c,a,b):
    """Coefficients of C(W+aV,bV), ordered by increasing power of W."""
    d=len(c)-1
    return [sum(c[i]*comb(i,k)*a**(i-k)*b**(d-i) for i in range(k,d+1))
            for k in range(d+1)]


def binary(c,U,V):
    return sum(n*U**i*V**(len(c)-1-i) for i,n in enumerate(c))


def certify(p,edge,verbose=False):
    groups=defaultdict(dict)
    for (i,j,k),v in p.items():
        if edge and k: raise ArithmeticError("third variable on edge")
        key=(0,2*i+j) if edge else (j,2*i+k)
        groups[key][i]=v
    residual=Poly()
    blocks=[]
    V=Y**2 if edge else Z**2
    total=p.copy()
    for (j,m),group in sorted(groups.items()):
        low,high=min(group),max(group)
        d=high-low
        g=gcd(*group.values())
        c=[group.get(i,0)//g for i in range(low,high+1)]
        outer=(low,m-2*high,0) if edge else (low,j,m-2*high)
        if min(outer)<0: raise ArithmeticError("monomial factor")
        fac=g*Poly({outer:1})
        block=fac*binary(c,X,V)
        if all(t>=0 for t in c):
            residual+=block
            continue
        a,b=EDGE_CUTS[m] if edge else (5,6)
        right=shifted(c,a,b)
        left=shifted(c[::-1],b,a)
        if min(right+left)<0: raise ArithmeticError("negative shifted coefficient")
        if b**d*binary(c,X,Y)!=binary(right,b*X-a*Y,Y):
            raise ArithmeticError("right shift")
        if a**d*binary(c,X,Y)!=binary(left,a*Y-b*X,X):
            raise ArithmeticError("left shift")
        blocks.append((j,m,outer,g,c,a,b,right,left))
        if verbose:
            print("j,m",j,m,"factor",g,outer,"coefficients",c,
                  "cut",str(a)+"/"+str(b),"minima",min(right),min(left))
        for key,v in block.items():
            if total.pop(key)!=v: raise ArithmeticError("overlap")
    if total != residual or not residual or min(residual.values())<=0:
        raise ArithmeticError("residual")
    if edge:
        if residual.get((2,0,0),0)<=0 or residual.get((0,2,0),0)<=0:
            raise ArithmeticError("edge witnesses")
    elif residual.get((0,0,0),0)<=0:
        raise ArithmeticError("interior witness")
    return residual,blocks


def main():
    for edge,p in enumerate(polynomials()):
        print("Boundary G" if edge else "Interior 4E")
        residual,blocks=certify(p,edge,True)
        stats=(max(map(sum,p)),len(p),sum(c<0 for c in p.values()),len(blocks))
        if stats!=((11,245,4,4),(13,93,12,9))[edge]:
            raise ArithmeticError("unexpected counts")
        print("degree, terms, negative terms, blocks",stats)
        print("unpaired positive coefficients",len(residual),"minimum",min(residual.values()))
        if edge: print("X^2 and Y^2 coefficients",residual[2,0,0],residual[0,2,0])
        else: print("constant coefficient",residual[0,0,0])
    print("PASS: 13 homogeneous blocks, 26 exact shifts and both positivity witnesses.")


if __name__=="__main__":
    main()
