"""Independent exact integer check from the printed binomial definition.

The convolution test is finite. The unrestricted proof is in Classification.lean.
Run with --symbolic to recompute both sign polynomials with SymPy over QQ.
"""
from argparse import ArgumentParser
from math import comb
from fractions import Fraction as Q


def row(n,m):
    return [comb(n+k,k)**m for k in range(n+1)]


def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out


def diff(n,m):
    a,b,c=(row(s,m) for s in [n-1,n,n+1])
    return [x-y for x,y in zip(mul(a,c),mul(b,b))]


def q2(n,m):
    if n<3: return diff(n,m)[2]
    a,b,c=(row2(n0,m) for n0 in (n-1,n,n+1))
    return a[1]+a[0]*c[0]+c[1]-2*b[1]-b[0]**2


def row2(n,m):
    return (n+1)**m,comb(n+2,2)**m


def check_rows(top):
    total=0
    for m in (2,3):
        for n in range(1,top+1):
            d=diff(n,m)
            if len(d)!=2*n+1 or d[0] or min(d[1:])<=0 or d[2]!=q2(n,m):
                raise ArithmeticError((n,m))
            total+=len(d)-1
    if diff(1,2)!=[0,1,20] or diff(1,0)[1]!=-1 or diff(1,1)[1]!=-1:
        raise ArithmeticError("small rows")
    cases=[(m,n,q2(n,m)) for m in range(4,25) for n in range(23,251)]
    if max(t for m,n,t in cases)>=0 or q2(7,5)!=-499140 or q2(22,4)<=0:
        raise ArithmeticError("higher powers")
    print("PASS: direct convolution, m=2,3; n=1..%d; %d positive coefficients."%(top,total))
    print("PASS: %d checks of q^2 at powers 4..24, rows 23..250."%len(cases))
    print("q^2 at m=4 n=22,23:",q2(22,4),q2(23,4))
    print("q^2 at m=5 n=7:",q2(7,5))


def check_symbolic():
    import sympy as sp
    import square_check
    X,Y,Z=sp.symbols("X Y Z")
    h,n,d=sp.symbols("h n d")
    a=n+h
    T=(n+1)*a+n*(a+1)
    P=216*h*n**3
    F=lambda y:T*y*(216*n**3+h**2+24*h*(y**2-1)-4*(y**2-1)**2)
    f=lambda w:w**2*(w+1)**2
    g=n**2*(f(a+d)+f(a-d))-2*(n+1)**2*(a**2-d**2)**2
    E=P*g+((a+d)*(h-d))**2*F(2*d+1)-((a-d)*(h+d))**2*F(2*d-1)
    G=(2*h-1)**2*(P*(n**2*f(2*n)-2*(n+1)**2*(4*n*h)**2)
        -(2*n*h)**2*F(2*(n-h)-1))+P*n**4*(4*(2*n+1)*(2*h-n))**2
    if sp.expand(E.subs(d,0)-2*h**4*a**2*T)!=0:
        raise ArithmeticError("center")
    half=sp.Rational(1,2)
    direct=[4*E.subs({h:X+Z+half,n:X+Y+2*Z+1,d:Z+half}),
            G.subs({h:X+Y+half,n:X+2*Y+1})]
    for i,p in enumerate(square_check.polynomials()):
        q=sp.Poly(direct[i],X,Y,Z,domain=sp.ZZ)
        if q.as_dict()!=dict(p):
            raise ArithmeticError("direct formula mismatched")
        print("PASS: SymPy unscaled identity",i+1,"terms",len(q.terms()))
        residual,blocks=square_check.certify(p,i)
        def form(seq,u,v):
            return sum(t*u**k*v**(len(seq)-1-k) for k,t in enumerate(seq))
        for _,_,_,_,c,a,b,R,L in blocks:
            w=form(c,X,Y)
            if (min(R+L)<0 or sp.expand(form(R,b*X-a*Y,Y)-b**(len(c)-1)*w)
                or sp.expand(form(L,a*Y-b*X,X)-a**(len(c)-1)*w)):
                raise ArithmeticError("shifted block")
    print("PASS: full symbolic check of the centered value and all 26 shifts.")


def demo(n=6,j=7):
    h=Q(j,2)
    a=h+n
    P=216*h*n**3
    N=P*n**4*(n+1)**2
    T=(n+1)*a+n*(a+1)
    F=lambda y:T*y*(216*n**3+h**2+24*h*(y*y-1)-4*(y*y-1)**2)
    u=lambda r,k:comb(r+k,k)
    A=lambda k,l:(u(n-1,k)*u(n+1,l))**2
    C=lambda k,l:(u(n,k)*u(n,l))**2
    H=lambda k,l:(u(n-1,k)*u(n-1,l)*(n+l)*k)**2*F(k-l-1)
    x=j-n
    b=A(x,n)+(A(x-1,n+1) if x else 0)-2*C(n,x)
    vals=[("edge",b,b-H(n,x)/N)]
    for k in range(x+1,(j//2)+1):
        l=j-k
        g=A(k,l)+A(l,k)-2*C(k,l)
        shift=(H(k+1,l-1) if l else 0)-H(k,l)
        count=1 if k!=l else 2
        vals.append((str((k,l)),Q(g,count),Q(g,count)+shift/(N*count)))
    q=diff(n,2)[j]
    if sum(a for _,a,b in vals)!=q or sum(b for _,a,b in vals)!=q or min(b for _,a,b in vals)<=0:
        raise ArithmeticError("demo")
    print("Row",n,"degree",j,"coefficient",q)
    for name,before,after in vals: print(name,before,after)


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--rows",type=int,default=125,help="last positive row to check")
    cli.add_argument("--symbolic",action="store_true",help="use optional SymPy")
    args=cli.parse_args()
    if args.rows<1: cli.error("--rows must be positive")
    check_rows(args.rows)
    demo()
    if args.symbolic: check_symbolic()
