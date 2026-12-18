"""Check the algebra in the short asymptotic argument from the centered quartic.

This is a polynomial-identity and numerical check. Uniformity and the
compactness arguments are proved in the accompanying text, not by sampling.
Python 3.10+, SymPy and mpmath.
"""
import sympy as S
import mpmath as mp

def check(x,y,name):
    if S.cancel(x-y)!=0:
        raise ArithmeticError((name,S.factor(x-y)))


def coefficients():
    s,w,m,y,H,t,e=S.symbols('s w m y H t e')
    n=t*t
    h=n-m*t
    b=h+s*t
    a=h-s*t
    r=2*s*t
    z=y*t
    i,j=h+z,h-z
    X,Y=n+i,n+j
    U=n**2*(X**2*(X+1)**2+Y**2*(Y+1)**2)-2*(n+1)**2*X**2*Y**2
    V=X**2*j**2*(2*z+1)-i**2*Y**2*(2*z-1)
    Q=S.Poly(S.expand(h*U+2*(n+1)*(n+h)*V),t)
    q0=(1-2*y*y)**2
    q1=-m*(2*y**4-11*y*y+4)
    assert_degree=lambda p,k:check(p.degree(),k,'degree')
    assert_degree(Q,10)
    check(Q.nth(10),8*q0,'quartic lead')
    check(Q.nth(9),8*q1,'quartic next')
    D=(n+a-1)*(b+1)
    I=a*(n+b)*(n+b+1)*(n+b+2)
    O=D*(n+a)*(n+a+1)
    K=a*(b+1)*(a+b+3*n+1)-n**3+n
    check(I-O,(r+1)*K,'endpoint factors')
    N=2*h*n**2*K*(I+O)-4*(n+1)*(n+h)*a*a*(n+b)**2*D**2
    Np=S.Poly(N,t)
    assert_degree(Np,18)
    den=S.Poly(8*t**10*D**2,t)
    assert_degree(den,18)
    c0=3+2*s**2-4*m**2
    c1=6*m**3+4*m**2*s-8*m*s**2-4*m-2*s**3-s
    check(Np.nth(18),c0*den.nth(18),'endpoint lead')
    check(Np.nth(17),c0*den.nth(17)+c1*den.nth(18),'endpoint next')
    # Total degree and cancellations used when s is unbounded.
    Nn,cc,rr=S.symbols("n c r")
    v=N.subs({m:(cc+rr/2)/t,s:rr/(2*t)})
    v=S.Poly(S.cancel(v),t)
    if any(k[0]%2 for k in v.monoms()):raise ArithmeticError("odd")
    v1=S.Poly(sum(w0*Nn**(k0[0]//2) for k0,w0 in v.terms()),Nn,cc,rr)
    if v1.total_degree()>10 or v1.degree(Nn)>9:raise ArithmeticError("degree")
    check(S.Poly(v1.as_expr(),Nn).nth(9),96,'n^9 term')
    # Logarithmic weight ratio on one step through order 2.
    log2=lambda x:x-x**2/2
    jump=2*(log2(-(m-y)*e/2)-log2(-(m-y)*e+e**2)
            +log2(-(m+y)*e)-log2(-(m+y)*e/2-e**2/2))
    potential=(s**2-y**2)*(1+S.Rational(3,2)*m*e)
    err=S.Poly(jump-potential.subs(y,y+e)+potential,e)
    for k in range(3):check(err.nth(k),0,'log step')
    # Integrated moments, with y^(2j) weighted by exp(s^2-y^2).
    moments=[H]
    for j0 in range(1,4):
        moments.append(((2*j0-1)*moments[-1]-s**(2*j0-2))/2)
    def ave(g):
        p=S.Poly(g,y)
        if p.degree()>6 or any(k[0]%2 for k in p.monoms()):
            raise ArithmeticError("moment")
        return sum(p.nth(2*k)*v for k,v in enumerate(moments))
    I0=ave(q0)
    I1=ave(q1+S.Rational(3,2)*m*(s**2-y**2)*q0)+(q0.subs(y,s)-I0)/(2*s)
    check((I0+c0)/4,(1+H)/2-m**2,'limit profile')
    U1=(I1+c1)/4
    check(U1, (3*m*s**2/4-15*m/8-1/(4*s))*H + 3*m**3/2+m*m*s-m*s*s-m/8-s/2+1/(4*s),'correction')
    print('PASS  quartic, endpoint, tail orders, logarithmic weights, integrated profile and linear correction')


def numbers():
    mp.mp.dps=60
    h=lambda x:mp.sqrt((1+mp.quad(lambda u:mp.exp(x*x*(1-u*u)),[0,1]))/2)
    s=mp.findroot(lambda t:mp.diff(h,t)-1,(mp.mpf(1),mp.mpf('1.5')))
    m=h(s)
    alpha=m-s
    # Integrate the uncollected terms afresh, independently of the formula.
    q0=lambda y:(1-2*y**2)**2
    q1=lambda y:-m*(2*y**4-11*y*y+4)
    av=lambda f:mp.quad(lambda y:mp.exp(s*s-y*y)*f(y),[0,s])/s
    j1=av(lambda y:q1(y)+mp.mpf('1.5')*m*(s*s-y*y)*q0(y))+(q0(s)-av(q0))/(2*s)
    d1=6*m**3+4*m**2*s-8*m*s**2-4*m-2*s**3-s
    beta=(d1+j1)/(8*m)
    A=1/alpha**2
    print('Numerical diagnostics (not interval certificates)')
    for label,v in [('s_star',s),('alpha',alpha),('G_star',(d1+j1)/4),('A',A),('B',-1-2*A*beta),('derivative limit',alpha*m)]:
        print(label,mp.nstr(v,38))

if __name__=="__main__":
    coefficients()
    numbers()
