"""Rigorous rational enclosures for the limiting constants. Standard library only.

All signs are decided with integers/Fraction. Rounded decimal text is for readers.
The positive moment series is from the elementary integral for H(s). No numerical
quadrature, special-function implementation or assumed input roots are used.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from decimal import Decimal, localcontext
import math


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q

    def __post_init__(self):
        object.__setattr__(self, "lo", Q(self.lo))
        object.__setattr__(self, "hi", Q(self.hi))
        require(self.lo <= self.hi, "unordered interval")

    @staticmethod
    def wrap(x):
        return x if isinstance(x, I) else I(x, x)

    def __add__(self, x):
        x = I.wrap(x)
        return I(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        x = I.wrap(x)
        values = [a*b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return I(min(values), max(values))

    __rmul__ = __mul__

    def inverse(self):
        require(self.lo*self.hi > 0, "possible zero divisor")
        return I(1/self.hi, 1/self.lo)

    def __truediv__(self, x):
        return self * I.wrap(x).inverse()

    def __rtruediv__(self, x):
        return self.inverse() * x

    def __pow__(self, k):
        require(type(k) is int and k >= 0, "need natural power")
        if k == 0:
            return I(1, 1)
        a, b = self.lo**k, self.hi**k
        return I(0 if k % 2 == 0 and self.lo <= 0 <= self.hi else min(a,b), max(a,b))

    def outer(self, places=52):
        scale = 10**places
        a = (self.lo*scale).__floor__()
        b = (self.hi*scale).__ceil__()
        return I(Q(a,scale), Q(b,scale))

    def sqrt(self, places=52):
        require(self.lo>=0, "negative radicand")
        scale = 10**places
        floor_root = lambda x: math.isqrt((x*scale*scale).__floor__())
        a,b = floor_root(self.lo),floor_root(self.hi)+1
        require(Q(a,scale)**2<=self.lo and Q(b,scale)**2>=self.hi,"square root enclosure")
        return I(Q(a,scale), Q(b,scale))

    def text(self, places=26):
        a=self.outer(places)
        with localcontext() as ctx:
            ctx.prec=places+10
            def fmt(q):
                return f"{Decimal(q.numerator)/Decimal(q.denominator):.{places}f}"
            return "["+fmt(a.lo)+", "+fmt(a.hi)+"]"


def H_point(x,terms=62):
    """H=sum a_k with a_0=1 and a_k/a_{k-1}=2s^2/(2k+1)."""
    x=Q(x)
    require(0<=x<=2 and terms>=8,"outside series implementation")
    y=2*x*x
    a=t=Q(1)
    for k in range(1,terms+1):
        a*=y/(2*k+1)
        t+=a
    ratio=y/(2*terms+3)
    require(ratio<1,"series tail")
    return I(t,t+a*ratio/(1-ratio)).outer()


def h_box(s):
    # H is increasing on s >= 0.
    return I(H_point(s.lo).lo,H_point(s.hi).hi)


def crit(s):
    """Sign of g'(s)=H'(s)/(4 sqrt((1+H)/2))-1."""
    h=H_point(s)
    hp=(2*s-1/s)*h+1/s
    return hp/(4*((1+h)/2).sqrt())-1


def profile_1(s,m,h):
    return h*(3*m*s*s/4-3*m/8-1/(4*s)) - 3*m**3/2 + m*m*s - m*s*s + 11*m/8 - s/2 + 1/(4*s)


def profile_2(s,m,h):
    return (108*h*m**2*s**6+60*h*m**2*s**4-3*h*m**2*s**2-72*h*m*s**3
           +36*h*m*s+28*h*s**6-72*h*s**4-21*h*s**2+24*h-336*m**4*s**2
           +576*m**3*s**3-570*m**2*s**4+435*m**2*s**2+192*m*s**5-528*m*s**3
           -36*m*s-48*s**6+134*s**4-91*s**2-24)/(192*s*s)


def derivatives(s,m,h):
    hp=(2*s-1/s)*h+1/s
    hpp=(2+1/(s*s))*h+(2*s-1/s)*hp-1/(s*s)
    pa=h*(3*s*s/4-Q(3,8))-9*m*m/2+2*m*s-s*s+Q(11,8)
    ps=pa+hp*(3*m*s*s/4-3*m/8-1/(4*s))+h*(3*m*s/2+1/(4*s*s))+m*m-2*m*s-Q(1,2)-1/(4*s*s)
    return pa,ps,hpp/4-1


def constants():
    a,b=Q(1),Q(3,2)
    require(crit(a).hi<0 and crit(b).lo>0,"critical bracket")
    for _ in range(115):
        x=(a+b)/2
        d=crit(x)
        if d.hi<0: a=x
        elif d.lo>0: b=x
        else: raise ArithmeticError("need a more precise enclosure")
    require(crit(a).hi<0 and crit(b).lo>0,"endpoint derivatives")
    s=I(a,b).outer(35)
    h=h_box(s)
    m=((1+h)/2).sqrt()
    alpha=m-s
    require(0<alpha.lo<alpha.hi<1,"critical parameter")
    A=1/alpha**2
    P=profile_1(s,m,h)
    beta=P/(2*m)
    Q2=profile_2(s,m,h)
    pa,ps,K=derivatives(s,m,h)
    J=ps-2*beta
    D=Q2+beta*pa-beta**2
    slope=alpha*m
    require(K.lo>0 and slope.lo>0,"nondegeneracy")
    v=beta**2*A-(D-J**2/(4*K))/slope
    v2=K/(4*slope)
    shift=-2*s*beta/alpha-J/K
    return {"s*":s,"alpha*":alpha,"H*":h,"A":A,"rho":2*s/alpha,
            "P*":P,"beta":beta,"B":-1-2*A*beta,"Q*":Q2,
            "K":K,"J":J,"D":D,"slope":slope,"v":v,"v2":v2,"shift":shift}


def main():
    vals=constants()
    fences={"A":("29.32366939447802213247","29.32366939447802213248"),
            "rho":("13.23505874339171418732","13.23505874339171418733"),
            "B":("-4.42934974615489347230","-4.42934974615489347229")}
    for name,v in vals.items():
        print(f"{name:8}",v.text())
        if name in fences:
            l,u=map(Q,fences[name])
            require(l<v.lo and v.hi<u,"outside decimal bracket: "+name)
    print("PASS: outward rational enclosures, critical derivative signs and three 20-place brackets.")


if __name__=="__main__":
    main()
