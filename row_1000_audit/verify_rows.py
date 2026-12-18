"""A standalone two-row check at c=1000, independent of the proposed cutoff formula.

Python 3.10+, SymPy. No local manuscript modules. All decisions use integers
and rational polynomials. The bracket is an input, never a proof premise.
Read README.md for the algebra reducing the large ranges.
"""
from hashlib import sha256
import sympy as S

C=1000
B=29_319_240
K=22_000


def require(x,why):
    if not x:
        raise ArithmeticError(str(why))


def kernel_check():
    # Symmetrized binomial convolution and zero-sum difference.
    n,h,z=S.symbols("n h z")
    i,j=h+z,h-z
    X,Y=n+i,n+j
    U=n**2*(X**2*(X+1)**2+Y**2*(Y+1)**2)-2*(n+1)**2*X**2*Y**2
    V=X**2*j**2*(2*z+1)-i**2*Y**2*(2*z-1)
    d=2*h
    L=2*n*d+d+4*n**2+4*n
    low=2*n*(d+2*n)*((n-d)*(d+2*n)+2*n-d)*(2*z)**2+2*n*(2*d*n+d+4*n**2+5*n+1)*(2*z)**4
    require(S.expand(4*(d*U+L*V)-low)==0,'low degree identity')
    f=S.Poly(h*U+2*(n+1)*(n+h)*V,z)
    require([i for (i,),v in f.terms()]==[4,2,0],'quartic shape')
    return n,h,f.nth(4),f.nth(2),f.nth(0)


def positive_on(g,x,left,right):
    # (1+y)^deg(g) g((left+right*y)/(1+y)), including both endpoints.
    p=S.Poly(g,x)
    t=p.transform(S.Poly(left+right*x,x),S.Poly(1+x,x))
    require(t.degree()==p.degree() and min(t.all_coeffs())>0, ('interval',p))
    return [str(v) for v in t.all_coeffs()]


def large_ranges(b,constants):
    # Establish strict positivity for 1<=d<b analytically and then for
    # K<=r=2b-d<=b using a fixed-row polynomial, without asymptotics.
    N,H,A,D,E=constants
    n=b+C
    require(n>b>K and C>0,'range')
    r=S.symbols("r")
    a=b-r
    h=b-r/2
    A,D,E=[v.subs({N:n,H:h}) for v in (A,D,E)]
    positive_on(A,r,K,b)
    positive_on(4*A*E-D**2,r,K,b)
    mean=A*r*(r+2)*(3*r*r+6*r-4)/240+D*r*(r+2)/12+E
    den=(n+a-1)*(b+1)
    I=a*(n+b)*(n+b+1)*(n+b+2)
    O=den*(n+a)*(n+a+1)
    div,rem=S.div(S.expand(I**2-O**2),r+1,r)
    require(rem==0,'endpoint factor')
    crit=S.expand(den**2*(mean-4*(n+1)*(n+h)*a**2*(n+b)**2)+2*h*n**2*div)
    cert=positive_on(crit,r,K,b)
    print('  Tail degree:',len(cert)-1,'positive shifted coefficients:',len(cert))
    print('  Tail certificate SHA256:',sha256(','.join(cert).encode('ascii')).hexdigest())


def small_ranges(b,bits):
    """Un-squared ratios are rounded down at every step. The error
    before squaring cannot exceed j units, by contraction at step j."""
    n=b+C
    unit=1<<bits
    # Use byte-aligned Kronecker substitution for products of interval
    # endpoints.  Each convolution digit is <=K*unit^4.
    width=((K*unit**4).bit_length()+7)//8
    require((1<<(8*width))>K*unit**4,'digit carry')
    def bounds(t):
        v=unit
        lo,hi=bytearray(),bytearray()
        for j in range(K):
            lo+=(v*v).to_bytes(width,'little')
            hi+=(min(unit,v+j)**2).to_bytes(width,'little')
            p=2*(b+t-j)
            q=n+b+2*t-j
            require(0<p<q,'ratio')
            v=v*p//q
        return int.from_bytes(lo,'little'),int.from_bytes(hi,'little')
    minus,mid,plus=map(bounds,(-1,0,1))
    def prod(u,v):return (u*v).to_bytes(2*K*width,'little')
    al,au=prod(minus[0],plus[0]),prod(minus[1],plus[1])
    ml,mu=prod(mid[0],mid[0]),prod(mid[1],mid[1])
    u=n+b
    F=(n*b*(u+1)*(u+2))**2
    G=((n+1)*(b+1)*u*(u-1))**2
    negative=[]
    for j in range(K):
        def get(buf):return int.from_bytes(buf[j*width:(j+1)*width],'little')
        lower=F*get(al)-G*get(mu)
        upper=F*get(au)-G*get(ml)
        require(lower<=upper and (lower>0 or upper<0), ('unresolved',b,j))
        if upper<0:negative.append(2*b-j)
    return negative


def run():
    constants=kernel_check()
    print('PASS  symbolic low-degree identity and even quartic')
    for b,goal in ((B-1,[58_625_246]), (B,[])):
        print('b =',b,'n =',b+C)
        large_ranges(b,constants)
        results=[small_ranges(b,bits) for bits in [128,160]]
        require(results==[goal,goal],(b,results))
        print('  d=1..%d strictly positive'%(2*b-K))
        print('  Last %d coefficients enclosed twice. Negative degrees:'%K,results[0])
        print('  Strict positives:',2*b-len(goal),'zeros in 1..2b: 0')
    print('PASS  two specified rows only. No claim about earlier or later rows.')


if __name__=="__main__":
    run()
