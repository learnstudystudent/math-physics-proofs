"""Independent all-rational checks for the second-order lattice expansion.

Standard Python 3.10+. Uses neither the other certificates nor a CAS.
The sparse polynomial algebra is over Q. The variable s may have negative
exponents when reducing endpoint corrections. Numerical enclosures use
integer endpoints with a fixed common scale and directed rounding.
"""
from fractions import Fraction as Q
from math import isqrt

def check(cond,label):
    if not cond:
        raise ArithmeticError(label)

# Sparse polynomials with exact rational coefficients.
class Poly:
    def __init__(self,c):
        self.c={k:Q(v) for k,v in c.items() if v}
    @staticmethod
    def make(a):
        return a if isinstance(a,Poly) else Poly({():Q(a)})
    @staticmethod
    def var(name):
        return Poly({((name,1),):1})
    def __add__(self,other):
        c=self.c.copy()
        for k,v in self.make(other).c.items():
            c[k]=c.get(k,0)+v
        return Poly(c)
    __radd__=__add__
    def __neg__(self):
        return Poly({k:-v for k,v in self.c.items()})
    def __sub__(self,a): return self+(-a)
    def __rsub__(self,a): return -self+a
    def __mul__(self,a):
        right=self.make(a).c
        c={}
        for p,x in self.c.items():
            for q,y in right.items():
                d=dict(p)
                for i,j in q:
                    d[i]=d.get(i,0)+j
                z=tuple(sorted((i,j) for i,j in d.items() if j))
                c[z]=c.get(z,0)+x*y
        return Poly(c)
    __rmul__=__mul__
    def __pow__(self,k):
        if k<0:
            check(len(self.c)==1,'monomial inverse')
            key,v=next(iter(self.c.items()))
            return Poly({tuple((a,b*k) for a,b in key):v**k})
        t=self.make(1)
        for _ in range(k):
            t=t*self
        return t
    def __truediv__(self,a):
        return self*self.make(a)**(-1)
    def __rtruediv__(self,a):
        return a*self**(-1)
    def diff(self,name):
        out={}
        for key,x in self.c.items():
            d=dict(key)
            j=d.get(name,0)
            if j:
                d[name]-=1
                out[tuple(sorted((a,b) for a,b in d.items() if b))]=x*j
        return Poly(out)
    def part(self,name):
        for key,v in self.c.items():
            d=dict(key)
            j=d.pop(name,0)
            yield Poly({tuple(sorted(d.items())):v}),j
    def coeff(self,name,j):
        return sum((p for p,k in self.part(name) if j==k),Poly({}))
    def sub(self,name,a):
        return sum((p*(a**j) for p,j in self.part(name)),Poly({}))
    def at(self,**vals):
        v=I(0)
        for key,x in self.c.items():
            t=I(x)
            for name,j in key:
                t=t*vals[name]**j
            v=v+t
        return v
    def zero(self,label):
        check(not self.c,(label,list(self.c.items())[:4]))

e,m,y,s,H=map(Poly.var,('e','m','y','s','H'))

def kernel():
    g0=1-m**2+(2*m**2-1)*y**2
    g1=m*(1-3*m**2/2+(6*m**2-Q(13,2))*y**2+2*y**4)
    g2=((-7*m**4+9*m**2-2)/4+(46*m**4-78*m**2+11)*y**2/4
        +(10*m**2-Q(11,4))*y**4+y**6/2)
    def frac(x,z):
        # L(x)^2 R(z)^2, directly in the original normalization.
        num=((1-e*x)*(2-e*z+e**2)*(2-e*z+2*e**2))**2
        den=((2-e*x)*(2-e*x-e**2)*(1+e**2)*(1-e*z+e**2))**2
        return num,den
    a,b=frac(m+y,m-y)
    c,d=frac(m-y,m+y)
    for r in (b,d):
        (r.coeff('e',0)-16).zero('kernel denominator')
    error=a*d+c*b-2*b*d*(1+e**4*g0+e**5*g1+e**6*g2)
    for j in range(7):
        error.coeff('e',j).zero(('kernel',j))
    b0=s**2-y**2
    l1=3*m*b0/2
    l2=(7*m**2-3)*b0/4+7*(s**4-y**4)/24
    v=b0+e*l1+e**2*l2
    def logratio(t):
        return sum((-Q(2**j-1,j*2**j)*(e*t)**j for j in range(1,4)),Poly({}))
    error=v.sub('y',y+e)-v-2*(logratio(m+y)-logratio(m-y-e))
    v.sub('y',-s).zero('log V start')
    for j in range(4):
        error.coeff('e',j).zero(('log V difference',j))
    print('PASS. Symmetric rational kernel through degree 6 and log-weight difference through degree 3.')
    return g0,g1+l1*g0,g2+l1*g1+(l2+l1**2/2)*g0

def moment_reduce(p):
    # Mean of exp(s^2-y^2)*p over [-s,s].
    out=Poly({})
    for q,k in p.part('y'):
        check(k>=0 and k%2==0,'even moment')
        t=H
        for j in range(2,k+1,2):
            t=((j-1)*t-s**(j-2))/2
        out=out+q*t
    return out

def profiles():
    a0,a1,a2=kernel()
    F=moment_reduce(a0)
    P=moment_reduce(a1)+(a0.sub('y',s)-F)/(2*s)
    dy0=(a0.diff('y')-2*y*a0).sub('y',s)
    R=moment_reduce(a2)+(a1.sub('y',s)-P)/(2*s)+dy0/(12*s)
    # A second way to check endpoint constants: multiply by 2s+e.
    series=(2*s+e)*(F+e*P+e**2*R)
    checkseries=(2*s*(moment_reduce(a0)+e*moment_reduce(a1)+e**2*moment_reduce(a2))
                 +e*a0.sub('y',s)+e**2*(a1.sub('y',s)+dy0/6))
    for j in range(3):
        (series-checkseries).coeff('e',j).zero(('endpoint',j))
    (F-((1+H)/2-m**2)).zero('F')
    (P-(H*(3*m*s**2/4-3*m/8-1/(4*s))-3*m**3/2+m**2*s-m*s**2
        +11*m/8-s/2+1/(4*s))).zero('P')
    N=(H*(108*m**2*s**6+60*m**2*s**4-3*m**2*s**2-72*m*s**3
       +36*m*s+28*s**6-72*s**4-21*s**2+24)-336*m**4*s**2
       +576*m**3*s**3-570*m**2*s**4+435*m**2*s**2+192*m*s**5-528*m*s**3
       -36*m*s-48*s**6+134*s**4-91*s**2-24)
    (192*s**2*R-N).zero('Q numerator')
    Hp=(2*s-1/s)*H+1/s
    ds=lambda p:p.diff('s')+p.diff('m')+p.diff('H')*Hp
    dw=lambda p:p.diff('m')
    K=ds(ds(F))/2
    (dw(ds(F))+2).zero('Fsw')
    (dw(dw(F))+2).zero('Fww')
    (dw(F)+2*m).zero('Fw')
    (K-(ds(Hp)/4-1)).zero('K')
    print('PASS. Endpoint correction, exact moments, F,P,Q and F derivatives.')
    return {'P':P,'Q':R,'Ps':ds(P),'Pw':dw(P),'K':K}

def square_completion():
    a,b,c,u,r,k,L,g,h,q=map(Poly.var,('alpha','beta','c','u','r','K','M','Ps','Pw','Q'))
    # n=A(c-beta)^2+u-A*beta^2. Since 1/e=sqrt(n),
    # w=c*e=beta*e+alpha*sqrt(1-(u-A*beta^2)*e^2).
    A=1/a**2
    w=a+b*e-a*(u-A*b**2)*e**2/2
    eq=(w-b*e)**2-a**2*(1-(u-A*b**2)*e**2)
    for j in range(4):
        eq.coeff('e',j).zero(('w shift',j))
    rho=2*s/a
    t=(r-rho*c)/2+s*b/a
    (t-r/2+s*(c-b)/a).zero('lattice sign')
    dw=w-a
    series=-2*L*dw+k*t**2*e**2-2*t*e*dw-dw**2+e*(2*L*b+g*t*e+h*dw)+e**2*q
    J,D,lam=g-2*b,q+b*h-b**2,a*L
    for j in range(2):
        series.coeff('e',j).zero(('order cancellation',j))
    quadratic=k*t**2+J*t+D+lam*(u-A*b**2)
    (series.coeff('e',2)-quadratic).zero('Taylor regrouping')
    v=A*b**2-(D-J**2/(4*k))/lam
    v2=k/(4*lam)
    eta=-2*s*b/a-J/k
    (quadratic-lam*(u-v+v2*(r-rho*c-eta)**2)).zero('completed square')
    print('PASS. Both shifts, Taylor signs, lattice centre and completed square.')

SCALE=10**82
class I:
    """Outward rounding using integer endpoints in units of 10^-82."""
    def __init__(self,v):
        t=Q(v)*SCALE
        self.lo,self.hi=t.__floor__(),t.__ceil__()
    @classmethod
    def raw(cls,a,b):
        check(type(a) is int and type(b) is int and a<=b,'interval endpoints')
        t=cls.__new__(cls)
        t.lo,t.hi=a,b
        return t
    @staticmethod
    def of(x):
        return x if isinstance(x,I) else I(x)
    def __add__(self,v):
        v=self.of(v)
        return I.raw(self.lo+v.lo,self.hi+v.hi)
    __radd__=__add__
    def __neg__(self): return I.raw(-self.hi,-self.lo)
    def __sub__(self,x): return self+(-x)
    def __rsub__(self,x): return x+(-self)
    def __mul__(self,x):
        x=self.of(x)
        t=[a*b for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return I.raw(min(t)//SCALE,-((-max(t))//SCALE))
    __rmul__=__mul__
    def inv(self):
        check(self.lo*self.hi>0,'inverse')
        return I.raw(SCALE**2//self.hi,-((-SCALE**2)//self.lo))
    def __truediv__(self,x): return self*self.of(x).inv()
    def __rtruediv__(self,x): return self.inv()*x
    def __pow__(self,k):
        t=I(1)
        for _ in range(abs(k)):
            t=t*self
        return t.inv() if k<0 else t
    def sqrt(self):
        check(self.lo>=0,'sqrt')
        return I.raw(isqrt(SCALE*self.lo),isqrt(SCALE*self.hi)+1)
    def show(self,digits=32):
        power=10**digits
        factor=SCALE//power
        def fmt(x):
            a,b=divmod(abs(x),power)
            return ('-' if x<0 else '')+str(a)+'.'+str(b).zfill(digits)
        return '['+fmt(self.lo//factor)+', '+fmt(-((-self.hi)//factor))+']'

def Hbox(x):
    # Sum j=0..100. All subsequent ratios at most 2*x^2/203.
    xx=x*x*2
    total=term=I(1)
    for j in range(1,101):
        term=term*xx/(2*j+1)
        total=total+term
    ratio=xx/203
    check(0<=ratio.lo<=ratio.hi<SCALE,'tail ratio')
    tail=term*ratio/(1-ratio)
    return I.raw(total.lo,total.hi+tail.hi)

def crit(x):
    h=Hbox(x)
    return ((2*x-1/x)*h+1/x)/(4*((1+h)/2).sqrt())-1

def enclosures(profiles):
    a,b=Q(1),Q(3,2)
    check(crit(I(a)).hi<0 and crit(I(b)).lo>0,'initial bracket')
    for _ in range(175):
        x=(a+b)/2
        u=crit(I(x))
        if u.hi<0: a=x
        elif u.lo>0: b=x
        else: raise ArithmeticError('insufficient precision for isolating s*')
    check(crit(I(a)).hi<0 and crit(I(b)).lo>0,'final bracket')
    t=I.raw(I(a).lo,I(b).hi)
    h=Hbox(t)
    M=((1+h)/2).sqrt()
    a=M-t
    check(a.lo>0 and t.lo>SCALE,'critical parameters')
    v={k:p.at(s=t,H=h,m=M) for k,p in profiles.items()}
    b=v['P']/(2*M)
    A=1/a**2
    B=-1-2*A*b
    rho=2*t/a
    J,D,K,lam=v['Ps']-2*b,v['Q']+b*v['Pw']-b**2,v['K'],a*M
    check(lam.lo>0 and K.lo>0,'nondegenerate')
    offset=A*b**2-(D-J**2/(4*K))/lam
    curvature=K/(4*lam)
    eta=-2*t*b/a-J/K
    check(0<curvature.lo and curvature.hi<4*SCALE,'lattice curvature')
    z={'s*':t,'H*':h,'m*':M,'alpha':a,'beta':b,'A':A,'B':B,**v,
       'J':J,'D':D,'lambda':lam,'rho':rho,'eta':eta,'v':offset,'v2':curvature,
       'v-v2/4':offset-curvature/4,'v+1':offset+1}
    for name,u in z.items():
        check(u.hi-u.lo<10**40,('insufficient precision',name))
    return z

def verify():
    polynomials=profiles()
    square_completion()
    values=enclosures(polynomials)
    fences={
        'rho':('13.23505874339171418732','13.23505874339171418733'),
        'eta':('-3.11516612675716855725','-3.11516612675716855724'),
        'v':('-0.34940398497620948504','-0.34940398497620948503'),
        'v2':('2.97717448896282445524','2.97717448896282445525'),
        'v-v2/4':('-1.09369760721691559885','-1.09369760721691559884'),
        'v+1':('0.65059601502379051496','0.65059601502379051497')}
    for name,t in values.items():
        print(f'{name:8}',t.show())
        if name in fences:
            lo,hi=map(Q,fences[name])
            check(lo*SCALE<t.lo<=t.hi<hi*SCALE,('decimal fences',name))
    print('PASS. Rational enclosures and sign tests.')

if __name__=='__main__':
    verify()
