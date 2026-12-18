"""Exact sign tests for whole coefficient rows, using integer arithmetic.

See the note for the low-degree proof and the polynomial sufficient test.
The calls to check_row do not use the asymptotic theorem. The constants
only choose which rows to test, never their signs. Python 3.10+.
"""
from math import comb, isqrt
from fractions import Fraction as Q
import argparse
from check_constants import require, constants


def integer_coeffs(c,b):
    """Unscaled direct products; deliberately slow reference for small cases."""
    n=b+c
    def coeff(t):
        return [comb(n+t+k,k)**2 for k in range(b+t+1)]
    def mul(x,y):
        result=[0]*(len(x)+len(y)-1)
        for i,u in enumerate(x):
            for j,v in enumerate(y):
                result[i+j]+=u*v
        return result
    l,m,u=map(coeff,(-1,0,1))
    return [a-b for a,b in zip(mul(l,u),mul(m,m))]


def top_ratio(c,b):
    n=b+c
    s=n+b
    return (n*b*(s+1)*(s+2))**2, ((n+1)*(b+1)*s*(s-1))**2


def tail_poly(c,b,r):
    """240 D^2 times the unweighted quartic average plus the endpoint term.

    a=b-r, t=2h. The polynomial has degree at most 7 in r for fixed c,b.
    """
    n=b+c
    a=b-r
    t=a+b
    D=(n+a-1)*(b+1)
    I=a*(n+b)*(n+b+1)*(n+b+2)
    O=D*(n+a)*(n+a+1)
    K=a*(b+1)*(a+b+3*n+1)-n**3+n
    J=t*n*n*K*(I+O)-2*(n+1)*(t+2*n)*a*a*(n+b)**2*D**2
    A=8*t*n*n+8*t*n+t+16*n**3+20*n*n+4*n
    twice_B=-4*t**3*n-t**3-10*t*t*n*n-4*t*t*n+2*t*n*n+8*n**4+8*n**3
    M240=(A*r*(r+2)*(3*r*r+6*r-4)+10*twice_B*r*(r+2)+15*t**3*(t+2*n)**2)
    return D*D*M240+240*J


def transformed_coefficients(c,b,start):
    """Coefficients of 7!(1+u)^7 P((start+b*u)/(1+u)).

    Interpolate on the integer grid r=0,...,7, then homogenize the
    Lagrange basis. The positive factor 7! clears all denominators.
    """
    ans=[0]*8
    for j in range(8):
        v=[tail_poly(c,b,j)*comb(7,j)*(-1)**(7-j)]
        for i in range(8):
            if i==j: continue
            w=[0]*(len(v)+1)
            for m,t in enumerate(v):
                w[m]+=t*(start-i)
                w[m+1]+=t*(b-i)
            v=w
        ans=[x+y for x,y in zip(ans,v)]
    return ans


def polynomial_tail_ok(c,b,start):
    if start>b: return True
    a=transformed_coefficients(c,b,start)
    return min(a)>=0 and a[0]>0 and a[-1]>0


def cut(c,b):
    """First unchecked deficit; tail can be certified by a polynomial."""
    # Tight enough for a quick all-degree test. The doubling loop is a
    # safeguard: if it fails, all deficits through b are checked directly.
    k=min(b+1,6*(isqrt(b+c)+1))
    while k<=b and not polynomial_tail_ok(c,b,k):
        k=min(b+1,2*k)
    return k


def normalized(c,b,r):
    """4^r C_(2b-r) / binom(n+b,b)^4 via exact fractions."""
    n=b+c
    def seq(t):
        v=[Q(1)]
        for j in range(r):
            if j>=b+t:
                v.append(Q(0))
            else:
                v.append(v[-1]*Q(4*(b+t-j)**2,(n+b+2*t-j)**2))
        return v
    l,m,u=map(seq,(-1,0,1))
    num,den=top_ratio(c,b)
    return Q(num,den)*sum(l[i]*u[r-i] for i in range(r+1))-sum(m[i]*m[r-i] for i in range(r+1))


def packed_sequences(c,b,k,bits):
    # Each term lies in [0,1], use a fixed denominator 2^bits.
    # Base is a power of 256 exceeding every coefficient of the products.
    n=b+c
    step=(2*bits+k.bit_length()+7)//8
    def seq(t):
        lo=hi=1<<bits
        L=bytearray()
        U=bytearray()
        for j in range(k):
            L.extend(lo.to_bytes(step,'little'))
            U.extend(hi.to_bytes(step,'little'))
            if j>=b+t:
                lo=hi=0
            else:
                p=4*(b+t-j)**2
                q=(n+b+2*t-j)**2
                lo=lo*p//q
                hi=(hi*p+q-1)//q
        return int.from_bytes(L,'little'),int.from_bytes(U,'little')
    L,M,U=map(seq,(-1,0,1))
    def pack(v):
        return v.to_bytes((2*k)*step,'little')
    def diff(r):
        l=r*step
        u=l+step
        return [int.from_bytes(v[l:u],'little') for v in products]
    products=list(map(pack,(L[0]*U[0],L[1]*U[1],M[0]*M[0],M[1]*M[1])))
    return diff


def check_row(c,b,bits=152):
    require(c>=1 and b>=1 and bits>=8,"positive inputs required")
    num,den=top_ratio(c,b)
    k=cut(c,b)
    require(k>=1 and (k==b+1 or polynomial_tail_ok(c,b,k)),"tail")
    diff=packed_sequences(c,b,k,bits)
    neg=[]
    zeros=[]
    fallback=[]
    for r in range(k):
        L1,U1,L2,U2=diff(r)
        if num*L1>den*U2:
            continue
        if num*U1<den*L2:
            neg.append(r)
            continue
        fallback.append(r)
        v=normalized(c,b,r)
        if v<0: neg.append(r)
        if v==0: zeros.append(r)
    return neg,zeros,k,fallback


def reference():
    total=0
    for c in range(1,8):
        for b in list(range(1,25))+[31,50,73,101,130]:
            ns,zs,_,_=check_row(c,b,56)
            coeffs=integer_coeffs(c,b)
            neg=sorted(2*b-i for i,t in enumerate(coeffs) if t<0)
            z=sorted(2*b-i for i,t in enumerate(coeffs) if t==0 and i>0)
            require(ns==neg and zs==z,(c,b,"naive convolution mismatch"))
            total+=len(coeffs)
    neg,zeros,k,fb=check_row(2,108,10)
    require(fb and (neg,zeros)==check_row(2,108)[:2],"exact fallback not exercised")
    print("PASS: 203 rows, %d raw coefficients agree with unscaled integer convolution."%total)
    print("Fallback stress test:",len(fb),"ambiguous signs recomputed as exact fractions.")


def predicted(c,V):
    R=V["rho"]*c+V["shift"]
    i=round(R.lo)
    require(i==round(R.hi),"nearest lattice index not isolated")
    row=V["A"]*c**2+V["B"]*c+V["v"]-V["v2"]*(R-i)**2
    L,H=row.lo.__ceil__(),row.hi.__ceil__()
    require(L==H,"rounding not isolated")
    return i,row,L


def nearby(cs):
    vals=constants()
    print("c  real_edge  nearest_r  b_fail  b_pass  b_pass/c^2  neg_r_at_fail  packed_count  adjusted_error")
    from functools import lru_cache
    checked=lru_cache(maxsize=14)(check_row)
    for c in cs:
        j,x,b=predicted(c,vals)
        a=b
        while checked(c,a)[0]:
            a+=1
            require(abs(a-b)<50,"outside 50-row search radius")
        while a>1 and not checked(c,a-1)[0]:
            a-=1
            require(abs(a-b)<50,"outside 50-row search radius")
        fail,_,k,_=checked(c,a-1)
        require(fail and not checked(c,a)[0],("bracket",c))
        # Inspect three rows either side as a guard against secondary transitions.
        for d in range(-3,4):
            nn,z,_,_=checked(c,a+d)
            require(bool(nn)==(d<0),("local persistence",c,d))
        print(c,f"{float(x.lo):.7f}",j,a-1,a,f"{a/c**2:.9f}",','.join(map(str,fail)),k,a-b,flush=True)
    print("PASS: all displayed adjacent fail/pass pairs verified for all degrees.")
    print("A finite set of adjacent pairs alone does not identify the last failure.")


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--row",type=int,nargs=2,metavar=("C","B"))
    cli.add_argument("--scan",type=int,nargs="+",metavar="C")
    args=cli.parse_args()
    if args.row:
        c,b=args.row
        neg,z,k,fb=check_row(c,b)
        print("tested exact deficit range",0,k-1,"polynomial tail",k,b,"nonconstant low degrees",1,b-1)
        print("negative deficits",neg)
        print("zero deficits inside support",z,"exact fallbacks",len(fb))
    elif args.scan:
        nearby(args.scan)
    else:
        reference()
        nearby([1,2,3,4,5,6,8,10,15,20,30,50,100,150,300,500,1000])


if __name__=="__main__":
    main()
