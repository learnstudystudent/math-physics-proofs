"""Compute T(c) with the two-candidate and two-coefficient theorems.

Python 3.10+, standard library only. Run finite.py, infinite.py and sharp.py
to verify the supporting certificates. See Algorithm_zh.md for the proof.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, isqrt, prod
from argparse import ArgumentParser
from finite import require, ratio, check_row

SMALL=(None,25,108,250,452,711,1029,1405,1841,2336,2888,3499)

def H(s,bits):
    """Positive series, with outward dyadic rounding."""
    scale=1<<bits
    a,b=scale,scale
    lo,hi=scale,scale
    x=2*s*s
    for k in range(1,bits+1):
        p,q=x.numerator,x.denominator*(2*k+1)
        a=a*p//q
        b=(b*p+q-1)//q
        lo+=a
        hi+=b
        if b<=1:
            break
    t=x/(2*k+3)
    require(0<t<1,'H tail ratio')
    return Q(lo,scale),Q(hi,scale)+Q(b,scale)*t/(1-t)

def sign(s,bits):
    hl,hh=H(s,bits)
    require(2*s>1/s,'derivative factor')
    pl,ph=(2*s-1/s)*hl+1/s,(2*s-1/s)*hh+1/s
    if ph*ph<8*(1+hl): return -1
    if pl*pl>8*(1+hh): return 1
    return 0

@lru_cache(None)
def profile(nbits):
    bits=nbits+30
    left,right=Q(6,5),Q(5,4)
    require(sign(left,bits)<0 and sign(right,bits)>0,'critical bracket')
    # Two distinct trisection probes avoid a possible exact zero.
    while (right-left)*(1<<nbits)>1:
        x=(left*2+right)/3
        direction=sign(x,bits)
        if not direction:
            x=(left+right*2)/3
            direction=sign(x,bits)
        if not direction:
            bits+=20
            continue
        if direction<0: left=x
        else: right=x
    h0,h1=H(left,bits)[0],H(right,bits)[1]
    scale=1<<bits
    m0=Q(isqrt(floor((1+h0)*scale**2/2)),scale)
    m1=Q(isqrt(floor((1+h1)*scale**2/2))+1,scale)
    a0,a1=m0-right,m1-left
    require(a0>0 and m0>0 and h0>1,'profile domain')
    positive=lambda s,m,h: 3*m*s*s*h/4+m*m*s+11*m/8
    negative=lambda s,m,h: 3*m*h/8+3*m**3/2+m*s*s+s/2
    u=positive(left,m0,h0)-negative(right,m1,h1)+(1-h1)/(4*left)
    v=positive(right,m1,h1)-negative(left,m0,h0)+(1-h0)/(4*right)
    require(0<u<=v,'P enclosure')
    A0,A1=1/a1**2,1/a0**2
    B0,B1=-1-A1*v/m0,-1-A0*u/m1
    return left,right,A0,A1,B0,B1

def bracket(c):
    bits=32
    while True:
        s0,s1,A0,A1,B0,B1=profile(bits)
        y0,y1=c*c*A0+c*B0,c*c*A1+c*B1
        if y1-y0<Q(1,100):
            lower=floor(y0-Q(9,8))+1
            upper=ceil(y1-Q(3,10))
            require(0<=upper-lower<=1,'bracket')
            return lower,upper,bits
        bits*=2

def deficits(n,bits):
    while True:
        s0,s1,*_=profile(bits)
        scale=1<<bits
        root=isqrt(n*scale**2)
        x0=2*s0*root/scale-Q('2.34')
        x1=2*s1*(root+1)/scale-Q('2.34')
        if x1-x0<Q(1,100):
            z=tuple(range(ceil(x0-Q(3,4)),floor(x1+Q(3,4))+1))
            require(1<=len(z)<=2,'deficit count')
            return z
        bits*=2

def convolution(n,b,r,t,bits):
    """Binary enclosures for (a_{-t}*a_t)_r. Constant working storage."""
    lo=hi=1<<bits
    u=n+b
    for j in range(r):
        p=4*(b+t-j)**2
        q=(u+2*t-j)**2
        lo=lo*p//q
        hi=(hi*p+q-1)//q
    left,right=lo,hi
    for j in range(r):
        p=((b-t-j)*(u+2*t-r+j+1))**2
        q=((u-2*t-j)*(b+t-r+j+1))**2
        lo=lo*p//q
        hi=(hi*p+q-1)//q
        left+=lo
        right+=hi
    return left,right

def exact_product(n,b,r,t):
    # Common integer denominator for all terms, including the two end terms.
    u=n+b
    down=prod(range(u-2*t-r+1,u-2*t+1))**2
    up=prod(range(u+2*t-r+1,u+2*t+1))**2
    num=down*4**r*prod(range(b+t-r+1,b+t+1))**2
    total=num
    for j in range(r):
        p=((b-t-j)*(u+2*t-r+j+1))**2
        q=((u-2*t-j)*(b+t-r+j+1))**2
        num,remainder=divmod(num*p,q)
        require(remainder==0,'exact convolution')
        total+=num
    return Q(total,down*up)

def coefficient(n,b,r,bits):
    require(0<=r<=b-1,'support')
    p,q=ratio(n,b)
    for k in (bits,bits*2):
        u,v=convolution(n,b,r,1,k)
        x,y=convolution(n,b,r,0,k)
        if p*u>q*y:
            return 1,k
        if p*v<q*x:
            return -1,k
    z=p*exact_product(n,b,r,1)-q*exact_product(n,b,r,0)
    return int(z>0)-int(z<0),'exact'

def threshold(c):
    require(isinstance(c,int) and c>=1,'positive integer c')
    if c<len(SMALL):
        t=SMALL[c]
        return t,(t,t),[]
    lower,upper,bits=bracket(c)
    if lower==upper:
        return lower,(lower,upper),[]
    b=lower
    n=c+b
    require(n>=4096 and c*c<n,'large-shift domain')
    report=[]
    for r in deficits(n,bits):
        sign,precision=coefficient(n,b,r,max(96,4*n.bit_length()+32))
        report.append((r,sign,precision))
    answer=upper if any(t<0 for r,t,k in report) else lower
    return answer,(lower,upper),report

def self_test():
    for c in list(range(1,21))+[30,50,100,120,300,500]:
        t,(lo,hi),report=threshold(c)
        require(check_row(t+c-1,c,128)!=2 and check_row(t+c,c,128)==2,('boundary',c))
        if c>=12:
            for r,sign,bits in report:
                require(sign==coefficient(c+lo,lo,r,1)[0],('exact path',c,r))
    print('PASS. Adjacent whole rows and exact fallbacks verified.')

if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('c',type=int,nargs='*',help='positive inward shifts')
    cli.add_argument('--self-test',action='store_true')
    args=cli.parse_args()
    if args.self_test:
        self_test()
    if not args.c and not args.self_test:
        cli.print_help()
    for c in args.c:
        t,interval,tests=threshold(c)
        print(f'c={c} T={t} candidates={interval} tests(r,sign,precision)={tests}',flush=True)
