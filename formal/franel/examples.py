"""Validate ordinary powers directly. The proofs are in OrdinaryClass.lean."""
from __future__ import annotations
from argparse import ArgumentParser
from math import comb


def require(value, data):
    if not value:
        raise ArithmeticError(data)


def row(n, m):
    return [comb(n,k)**m for k in range(n+1)]


def multiply(left, right):
    ans = [0] * (len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            ans[i+j] += a*b
    return ans


def coefficients(n, m):
    a,b,c = [row(r,m) for r in [n-1,n,n+1]]
    return [x-y for x,y in zip(multiply(a,c),multiply(b,b))]


def direct(size):
    stats = {}
    for m in range(4):
        count=0
        for n in range(1,size+1):
            v=coefficients(n,m)
            require(len(v)==2*n+1 and v==v[::-1] and v[0]==0, (m,n,"symmetry"))
            require((min(v)>=0)==(m in (1,2) or (m==3 and (n==1 or n>=9))), (m,n,"row"))
            if m==0:
                require(v[n]==-1,(m,n,"middle"))
            if m==1:
                require(v==[0]*(2*n+1),(m,n,"zero"))
            if m==2:
                for j,t in enumerate(v[1:-1],1):
                    require(t==0 if n==j==2 else t>0,(m,n,j,t))
                    count+=int(t>0)
            if m==3:
                if n>=2:
                    require(4*v[2]==3*n*(n-1)*(n*n-9*n+6),(m,n,v[2]))
                if n>=9:
                    require(min(v[1:-1])>0,(m,n,"strict"))
                    count+=len(v)-2
        stats[m]=count
    require(stats[2]==size*size-1 and stats[3]==size*size-64,stats)
    print("Direct integer products for m=0,1,2,3 and 1 <= n <=",size)
    print("Strict interior f(2), except (2,2):",stats[2],"; f(3), n>=9:",stats[3])
    print("c(3,n,2) for n=2,...,9:",[coefficients(n,3)[2] for n in range(2,10)])
    for m in range(4,13):
        for n in range(1,31):
            v=coefficients(n,m)
            require((min(v)>=0)==(n==1),(m,n))
            if n>1: require(v[2]<0,(m,n,v[2]))
    checks=0
    for m in range(4,65):
        for n in range(2,501):
            q=[comb(r,2)**m for r in [n-1,n,n+1]]
            d=q[0]+q[2]-2*q[1]+((n-1)*(n+1))**m-n**(2*m)
            require(d<0,(m,n,d))
            checks+=1
    print("Negative quadratic coefficients in m=4..64, n=2..500:",checks)
    print("PASS: integer convolution and independent second-coefficient checks.")


def symbolic():
    """Second implementation, using SymPy exact polynomial rings."""
    import sympy as s
    from franel_check import groups,tables
    x,y,z=s.symbols("x y z")
    h,p,d=s.symbols("h p d")
    a=p-h
    u,v=a*(p-1),p*(a-1)
    J=3*h**3+7*h**2*p-3*h*p**2-5*p**3
    def flux(t):
        return t*(u**2+u*v+v**2)*(24*h**2*p**2*a**2+2*h*a**4+p*J*(t**2-1))
    def prod(r):
        return (r*(r-1))**3
    g=p**3*(prod(a-d)+prod(a+d))-2*(p-1)**3*(a**2-d**2)**3
    E=s.Poly(24*h**4*p**2*a**2*g+((p-h-d)*(h-d))**3*flux(2*d+1)
             -((p-h+d)*(h+d))**3*flux(2*d-1),h,p,d,domain="ZZ")
    def multidegree(theta):
        return s.Poly(theta,x,y,z,domain="ZZ").as_dict()
    def compare(table,f,tag):
        expect=multidegree(f)
        require(expect==dict(table),tag)
        require(min(expect.values())>0 and expect[(0,0,0)]>0,tag)
    def substitution(args,factor):
        # Polynomial addition and multiplication here use SymPy, not the code generator.
        v=[s.Poly(t,x,y,z,domain="QQ") for t in args]
        zero=s.Poly(0,x,y,z,domain="QQ")
        return sum((factor*c*v[0]**i*v[1]**j*v[2]**k
                    for (i,j,k),c in E.terms()),zero).as_expr()
    half=s.Rational(1,2)
    entries=[
        (x+z+2,2*x+2*z+y+5,z+2),
        (x+half,2*x+y+2,half),(x+3,2*x+y+7,1),
        (x+9*half,2*x+y+10,3*half),
        (3*half,y+10,3*half),(2,y+10,1),(5*half,y+10,3*half),(7*half,y+10,3*half)]
    data=list(tables())
    require(len(data)==len(entries),"domain count")
    for (tag,_,_,table),args in zip(data,entries):
        compare(table,substitution(args,2**17),tag)
    full=substitution((z*(1+x),z*(2+2*x+y),z),1)
    scaled=s.cancel(full/z**13)
    moved=s.Poly(scaled.subs(z,z+2)-1854662*x**8*(x-1)**2,z)
    R=groups()[2]
    require(moved.degree()==4,"shifted degree")
    for i,table in enumerate(R):
        compare(table,moved.nth(i),("layer",i))
    unshifted=moved.nth(0)+1854662*x**8*(x-1)**2
    neg={e:c for e,c in multidegree(unshifted).items() if c<0}
    require(neg=={(9,0,0):-3709324},neg)
    print("SymPy",s.__version__,"checks 8 direct tables and 5 shifted layers.")
    print("Sole negative coefficient before splitting:",neg)
    print("PASS: all symbolic comparisons.")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--rows",type=int,default=50)
    parser.add_argument("--symbolic",action="store_true")
    opt=parser.parse_args()
    if opt.rows<9: parser.error("Set --rows to at least 9")
    direct(opt.rows)
    if opt.symbolic: symbolic()
