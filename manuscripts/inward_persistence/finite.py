"""Finite part of the persistence theorem. Python 3.10+, no dependencies."""
from math import isqrt

def require(test, message):
    if not test:
        raise ArithmeticError(str(message))

def ptail(c,b,r):
    """240 D^2 times the quartic lower bound, also accepts polynomials."""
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

def seq(n,b,k,side,precision):
    """Floor (-1) or ceiling (+1) for 4^j times a coefficient/top ratio."""
    v=1<<precision
    vals=[]
    for j in range(k):
        vals.append(v)
        if j>=b:
            v=0
        else:
            q=(n+b-j)**2
            v=(4*(b-j)**2*v+(q-1 if side==1 else 0))//q
    return vals

def ratio(n,b):
    u=n+b
    return (n*b*(u+1)*(u+2))**2,((n+1)*(b+1)*u*(u-1))**2

def witness(n,b,p,q,r):
    """One upper bound only. Failure here says nothing by itself."""
    l=seq(n-1,b-1,r+1,1,64)
    m=seq(n,b,r+1,-1,64)
    h=seq(n+1,b+1,r+1,1,64)
    def term(a,b):
        return sum(x*y for x,y in zip(a,reversed(b)))
    return p*term(l,h)<q*term(m,m)

def tail_ok(c,b,k):
    """Positive coefficients of 7!(1+x)^7 P((k+bx)/(1+x))."""
    from math import comb
    coefficients=[0]*8
    for j in range(8):
        v=[ptail(c,b,j)*comb(7,j)*(-1)**(7-j)]
        for i in range(8):
            if i!=j:
                y=[0]*(len(v)+1)
                for h,u in enumerate(v):
                    y[h]+=u*(k-i)
                    y[h+1]+=u*(b-i)
                v=y
        coefficients=[a+d for a,d in zip(coefficients,v)]
    return min(coefficients)>0

def check_row(n,c,precision=84):
    b=n-c
    p,q=ratio(n,b)
    if p<q:
        return 0
    r=min(b,(12*isqrt(100*n)+25)//50)
    if witness(n,b,p,q,r):
        return 1
    k=min(5*(isqrt(n)+1),b+1)
    if k<=b and not tail_ok(c,b,k):
        k=b+1
    require(precision>=1,'precision')
    step=(2*precision+k.bit_length()+7)//8
    def pack(t,side):
        vals=seq(n+t,b+t,k,side,precision)
        return int.from_bytes(b''.join(v.to_bytes(step,'little') for v in vals),'little')
    def prod(a,b):
        return (a*b).to_bytes(2*k*step,'little')
    def term(x,i):
        return int.from_bytes(x[i*step:(i+1)*step],'little')
    m=pack(0,1)
    outer=prod(pack(-1,-1),pack(1,-1))
    inner=prod(m,m)
    if all(p*term(outer,i)>q*term(inner,i) for i in range(k)):
        return 2
    m=pack(0,-1)
    outer=prod(pack(-1,1),pack(1,1))
    inner=prod(m,m)
    require(any(p*term(outer,i)<q*term(inner,i) for i in range(k)),('unresolved',n,c))
    return 3

def verify(max_n=4096):
    stats=[0]*4
    print('c  first_passing_b  last_checked_b')
    for c in range(1,isqrt(max_n-1)+1):
        start=max(c+1,c*c+1)
        passed=None
        for n in range(start,max_n+1):
            kind=check_row(n,c)
            stats[kind]+=1
            if kind==2:
                if passed is None:
                    passed=n-c
            else:
                require(passed is None, ('reversal', c,n))
        if passed is not None:
            print(c,passed,max_n-c,flush=True)
    print('PASS. Range: 1 <= c < sqrt(n), 2 <= n <=',max_n)
    print('Rows:',sum(stats),'[top negative, witness negative, all positive, other negative]:',stats)
    require(sum(stats)==sum(max_n-c*c for c in range(1,isqrt(max_n-1)+1)), 'coverage')

if __name__=='__main__':
    verify()
