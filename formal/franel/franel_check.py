"""Franel certificates over the integers, with no external dependencies."""

from itertools import product


class Poly(dict):
    """Sparse three-variable polynomial over Z. Zero coefficients are omitted."""

    def __init__(self, x=0):
        if isinstance(x, int):
            x = {(0, 0, 0): x}
        super().__init__((e, a) for e, a in x.items() if a)

    def __add__(self, other):
        out = self.copy()
        for e, a in Poly(other).items():
            out[e] = out.get(e, 0) + a
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -a for e, a in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        for ((i, j, k), a), ((u, v, w), b) in product(self.items(), Poly(other).items()):
            e = (i + u, j + v, k + w)
            out[e] = out.get(e, 0) + a*b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, m):
        if m < 0:
            raise ValueError("negative power")
        out = Poly(1)
        for _ in range(m):
            out = out*self
        return out

    def divmon(self, a, u, v, w):
        """Exact division by a X^u Y^v Z^w, failing on any nonzero remainder."""
        out = {}
        for (i, j, k), b in self.items():
            e = (i-u, j-v, k-w)
            if min(e) < 0 or b % a:
                raise ArithmeticError(f"not divisible at {(i,j,k)}")
            out[e] = b//a
        return Poly(out)

    def sub2(self, x, y, z, degree):
        """Return 2^degree times self(x/2,y/2,z/2)."""
        xs, ys, zs = [[Poly(a)**i for i in range(degree+1)] for a in (x, y, z)]
        out = Poly()
        for (i, j, k), b in self.items():
            if i+j+k > degree:
                raise ArithmeticError("degree bound violated")
            out += (b << (degree-i-j-k)) * xs[i] * ys[j] * zs[k]
        return out


X, Y, Z = [Poly({e: 1}) for e in [(1,0,0), (0,1,0), (0,0,1)]]


def remainder(h,p,d):
    a=p-h
    u,v=a*(p-1),p*(a-1)
    T=u**2+u*v+v**2
    J=3*h**3+7*h**2*p-3*h*p**2-5*p**3
    P=24*h**4*p**2*a**2
    def F(y):
        return T*y*(24*h**2*p**2*a**2+2*h*a**4+p*J*(y**2-1))
    def f(t):return (t*(t-1))**3
    b=(a-d)*(h-d)
    c=(a+d)*(h+d)
    g=p**3*(f(a+d)+f(a-d))-2*(p-1)**3*(a*a-d*d)**3
    return P*g+b**3*F(2*d+1)-c**3*F(2*d-1)


# Each entry specifies the argument list, 2h, 2p, 2d, and the substitution over Q.
# In the three-variable case Z=(k-l-4)/2, X=l, Y=n-k-l.
DOMAINS=[
    ("far", "xyz", 2*X+2*Z+4,4*X+4*Z+2*Y+10,2*Z+4,
        "(x+z+2) (2*x+2*z+y+5) (z+2)"),
    ("one", "xy", 2*X+1,4*X+2*Y+4,1,"(x+1/2) (2*x+y+2) (1/2)"),
    ("two", "xy", 2*X+6,4*X+2*Y+14,2,"(x+3) (2*x+y+7) 1"),
    ("three","xy",2*X+9,4*X+2*Y+20,3,"(x+9/2) (2*x+y+10) (3/2)"),
    ("jThree","y",3,2*Y+20,3,"(3/2) (y+10) (3/2)"),
    ("jFour","y",4,2*Y+20,2,"2 (y+10) 1"),
    ("jFive","y",5,2*Y+20,3,"(5/2) (y+10) (3/2)"),
    ("jSeven","y",7,2*Y+20,3,"(7/2) (y+10) (3/2)"),
]


def tables():
    E=remainder(X,Y,Z)
    if any(k%2 for i,j,k in E):raise ArithmeticError("odd power in d")
    for name,params,H,N,D,expr in DOMAINS:
        p=E.sub2(H,N,D,17)
        if p.get((0,0,0),0)<=0 or min(p.values())<=0:
            raise ArithmeticError(name)
        yield name,params,expr,p


def groups():
    E=remainder(X,Y,Z)
    from math import comb
    M=[]
    H=[]
    for j in range(13,18):
        p=Poly({(a,b,0):v for (a,b,c),v in E.items() if a+b+c==j})
        M.append(p)
        H.append(p.sub2(2+2*X,4+4*X+2*Y,0,17).divmon(2**17,0,0,0))
    if sum(map(len,M))!=len(E):raise ArithmeticError("homogeneous decomposition")
    R=[sum(2**(j-i)*comb(j,i)*H[j] for j in range(i,5)) for i in range(5)]
    R[0]-=1854662*X**8*(X-1)**2
    if any(min(p.values())<=0 for p in R) or R[0][0,0,0]<=0:
        raise ArithmeticError("residual sign")
    P=E.sub2(2*Z*(1+X),2*Z*(2+2*X+Y),2*Z,17).divmon(2**17,0,0,0)
    C=sum(((Z-2)**i)*R[i] for i in range(5))+1854662*X**8*(X-1)**2
    if P!=Z**13*C:raise ArithmeticError("compressed identity")
    return M,H,R


def check():
    count=0
    for name,xs,expr,p in tables():
        print(name,"terms",len(p),"min",min(p.values()),"constant",p[0,0,0],
              "degree",max(sum(e) for e in p),"sum",sum(p.values()))
        count+=len(p)
    print("PASS: all eight strictly positive tables;",count,"total nonzero coefficients.")
    M,H,R=groups()
    for i,r in enumerate(R):
        print("shifted",i,"terms",len(r),"min",min(r.values()),"constant",r.get((0,0,0),0))
    print("PASS: a lower-memory proof of the far region split into five layers and a square.")


if __name__=="__main__":
    check()
