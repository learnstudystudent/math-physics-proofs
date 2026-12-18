"""Supplementary two-candidate theorem. Requires finite.py and infinite.py.
Everything including the constants is certified arithmetically.
"""
from fractions import Fraction as Q
from math import isqrt, comb, lcm
from collections import defaultdict
from infinite import (K,T,W0,E0,make_series,average,bernstein,bounds,exp_tail,
                      require,clear)
from finite import check_row

S=Q("1.255")
L=Q("1.16")
SS=Q("1.22204365466972547529629662")
AL=Q("0.18466765858215685055879090")
BE=Q("0.05847408965128829903621951")
EPS=Q(1,10**20)
KM=Q("0.1131")
KP=Q("0.037")
THETA=Q("1.17")
UP=Q(3,10)
LOW=Q(9,8)

def Hbounds(s):
    h=a=Q(1)
    for k in range(1,52):
        a*=2*s*s/(2*k+1)
        h+=a
    t=2*s*s/105
    require(0<t<1,'H')
    return h,h+a*t/(1-t)

def constants():
    # A, B and the first-order displacement.
    left,right=SS,SS+Q(1,10**26)
    def signed(s,sign):
        u,v=Hbounds(s)
        require(2*s-1/s>0,'H derivative')
        lo,hi=(2*s-1/s)*u+1/s,(2*s-1/s)*v+1/s
        return hi**2<8*(1+u) if sign<0 else lo**2>8*(1+v)
    require(signed(left,-1) and signed(right,1),'minimum')
    h0,h1=Hbounds(left)[0],Hbounds(right)[1]
    require((AL-Q(1,10**24)+right)**2<(1+h0)/2 and (1+h1)/2<(AL+Q(1,10**24)+left)**2,'alpha')
    a0,a1=AL-Q(1,10**24),AL+Q(1,10**24)
    m0,m1=left+a0,right+a1
    def pos(s,m,h):
        return 3*m*s*s*h/4+m*m*s+11*m/8
    def neg(s,m,h):
        return 3*m*h/8+3*m**3/2+m*s*s+s/2
    pmin=pos(left,m0,h0)-neg(right,m1,h1)+(1-h1)/(4*left)
    pmax=pos(right,m1,h1)-neg(left,m0,h0)+(1-h0)/(4*right)
    require(h0>1 and 2*m1*(BE-EPS)<pmin and pmax<2*m0*(BE+EPS),'beta')
    A0,A1=1/a1**2,1/a0**2
    B0,B1=-1-2*(BE+EPS)*A1,-1-2*(BE-EPS)*A0
    require(Q("29.32366939447802213")<A0<A1<Q("29.32366939447802214"),'A')
    require(Q("-4.42934974615489348")<B0<B1<Q("-4.42934974615489347"),'B')
    require(2*a0*KP>(BE+EPS)**2+UP*a1**2,'upper path')
    require(2*a0*Q(".1142")>(BE+EPS)**2+Q("1.135")*a1**2,'expanded path')
    require(a1+(BE+EPS)*E0+Q(".1142")*E0**2<W0,'expanded path inclusion')
    require(2*a1*KM+KM**2*E0**2<(BE-EPS)**2+LOW*a0**2,'lower path')
    require(a1+(BE+EPS)*E0+KM*E0**2<W0 and 0<KP<KM,'w domain')
    require(left-(THETA+Q(1,4))*E0>L and right+Q(3,8)*E0**2<S,'s domain')
    require(144*A0+12*(1+B0)-LOW>4096 and 24*A0+1+B0>0,'start')
    for c,t in enumerate((25,108,250,452,711,1029,1405,1841,2336,2888,3499),1):
        require(check_row(t+c-1,c)!=2 and check_row(t+c,c)==2,'small transition')
        require(c*c*A1+c*B1-LOW<t and t-1<c*c*A0+c*B0-UP,'small bound')
    print('PASS. Minimum, constants, path inclusion and all small shifts.')

def derivative(p,axis):
    out={}
    for key,v in p.items():
        if key[axis]:
            u=list(key)
            u[axis]-=1
            out[tuple(u)]=key[axis]*v
    return out

def magnitude(p,d):
    scale=Q("0.04"),Q("0.25"),Q("1.4")
    return sum(abs(v)*scale[0]**i*scale[1]**j*scale[2]**k for (i,j,k),v in p.items())/d

def analytic(a,pack,p,h,d):
    # Bounds used on complex polydiscs and real grids.
    require(sum(abs(v)*Q(".04")**i*Q("1.65")**j*Q("1.4")**(k+l)
                for (i,j,k,l),v in a.items())<40,'amplitude')
    require(exp_tail(Q("1.4")**2,T)<Q(1,10**20),'analytic exponential tail')
    require(magnitude(derivative(p,1),d)+magnitude(derivative(p,2),d)<100,'gradient')
    require(SS+EPS+(THETA+Q(1,4))/32+Q(3,8)/32**2+Q(".05")<Q("1.4"),'path s')
    require(SS-EPS-(THETA+Q(1,4))/32-Q(3,8)/32**2-Q(".05")>1,'path s lower')
    require(AL+EPS+(BE+EPS)/32+KM/32**2<Q(".25"),'path w')
    require(S*S+2*S/10+Q(".01")<Q("1.4")**2 and S+Q(".1")<Q("1.4"),'y disc')
    c,b,t=bounds(pack,h,d,S,W0)
    require((c+t)/E0**2<Q(13,10**6),'two-power error')
    print('PASS. Complex-disc bounds and relative errors.')

def geometry(p,d):
    s=derivative(p,2)
    ss=derivative(s,2)
    nw={k:-v for k,v in derivative(p,1).items()}
    box=[(0,E0),(0,W0),(L,S)]
    for name,poly,target in [('minus w derivative',nw,2),('s curvature',ss,Q('4.66'))]:
        x=bernstein(poly,d,box)
        print(name,'>=',x*10**8//1,'/ 10^8')
        require(x>target+Q(1,100),name)
    x=bernstein(derivative(p,1),d,box)
    print('w derivative >=',x*10**8//1,'/ 10^8')
    require(x>-Q("2.99"),'w derivative')
    x=bernstein(p,d,[(0,E0),(0,W0),(0,L)])
    print('before critical interval >=',x*10**8//1,'/ 10^8')
    require(x>Q(1,200),'left')
    return s

def path(p,d,kappa,tau,delta):
    # Exact restriction s=SS-tau*e+delta*e^2, w=AL+BE*e+kappa*e^2.
    scale=lcm(SS.denominator,AL.denominator,BE.denominator,tau.denominator,
              delta.denominator,kappa.denominator)
    def powers(q,degree):
        values=[(1,)]
        z=[int(t*scale) for t in q]
        for j in range(1,degree+1):
            prev=values[-1]
            next_row=[0]*(len(prev)+2)
            for k,x in enumerate(prev):
                for l,y in enumerate(z):
                    next_row[k+l]+=x*y
            values.append(next_row)
        return values
    ie,iw,is_=map(max,zip(*p))
    w=powers((AL,BE,kappa),iw)
    s=powers((SS,-tau,delta),is_)
    reduced=defaultdict(int)
    scale_powers=[scale**i for i in range(iw+is_+1)]
    for (i,j,k),v in p.items():
        c=v*scale_powers[iw+is_-j-k]
        for b,y in enumerate(w[j]):
            if y:
                reduced[i+b,k]+=c*y
    row=defaultdict(int)
    for (i,k),v in reduced.items():
        for c,z in enumerate(s[k]):
            if z:
                row[i+c]+=v*z
    return row,d*scale_powers[-1]

def path_bound(poly,den,offset,sign):
    q={(i-offset,0,0):v*sign for i,v in poly.items() if i>=offset and v}
    return bernstein(q,den,[(0,E0),(0,1),(0,1)])

def curves(p,s,d):
    def test(name,curve,offset,sign,target):
        t=path_bound(*curve,offset,sign)
        print(name,'>=',t*10**8//1,'/ 10^8')
        require(t>target,name)
    test('upper value',path(p,d,KP,THETA,0),2,1,Q(".004"))
    slope=path(s,d,KP,THETA,0)
    for sign in (-1,1):
        test('signed slope '+str(sign),slope,1,sign,-Q(".05"))
    for tau in (THETA-Q(1,4),THETA+Q(1,4)):
        test('negative witness '+str(tau),path(p,d,KM,tau,Q(3,8)),2,-1,Q(".004"))

if __name__=='__main__':
    constants()
    a,pack=make_series()
    p,h,d=average(a)
    analytic(a,pack,p,h,d)
    s=geometry(p,d)
    curves(p,s,d)
    print('PASS. Uniform two-candidate bracket.')
