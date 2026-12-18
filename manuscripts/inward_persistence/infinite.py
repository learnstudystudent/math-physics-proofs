"""Exact certificate for the unbounded part of the persistence theorem.
Python 3.10+ and SymPy. No floating point is used in any proof step.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, lcm
from collections import defaultdict
from sympy import Poly, symbols, QQ, ZZ
from finite import require, ptail

E0=Q(1,64)
W0=Q(929,5000)
K=10
T=27

def clear(p):
    den=lcm(*(int(q.denominator) for q in p.values()))
    return {i:int(q*den) for i,q in p.items() if q},den

@lru_cache(None)
def transform(d,lo,hi):
    """t^i -> (l+h*x)^i (1+x)^(d-i) scaled by den^d."""
    den=lcm(lo.denominator,hi.denominator)
    l,h=int(lo*den),int(hi*den)
    rows=[]
    for i in range(d+1):
        row=[0]*(d+1)
        for j in range(i+1):
            p=comb(i,j)*l**(i-j)*h**j*den**(d-i)
            for k in range(d-i+1):
                row[j+k]+=p*comb(d-i,k)
        rows.append([(j,a) for j,a in enumerate(row) if a])
    return rows,den**d

def bernstein(p,den,box):
    """Lower bound on a three-variable polynomial p/den."""
    deg=tuple(map(max,zip(*p)))
    for axis,(d,(lo,hi)) in enumerate(zip(deg,box)):
        rows,factor=transform(d,lo,hi)
        den*=factor
        out=defaultdict(int)
        for key,v in p.items():
            for j,b in rows[key[axis]]:
                out[key[:axis]+(j,)+key[axis+1:]]+=b*v
        p=out
    d0,d1,d2=deg
    least=None
    for i in range(d0+1):
        for j in range(d1+1):
            for k in range(d2+1):
                x=p.get((i,j,k),0)
                y=comb(d0,i)*comb(d1,j)*comb(d2,k)
                if least is None or x*least[1]<least[0]*y:
                    least=(x,y)
    return Q(least[0],least[1]*den)

def verify_far():
    n,r,c=symbols('n r c')
    pn,pr,pc=[Poly(x,n,r,c,domain=ZZ) for x in (n,r,c)]
    f=ptail(pc,pn-pc,pr)
    require(f.degree(r)<=7,'tail degree')
    p={(22-2*i-2*j-k,18-2*i-j-k,k):int(a) for (i,j,k),a in f.terms()}
    require(min(min(key) for key in p)>=0 and len(p)==len(f.terms()),'tail substitution')
    lower=bernstein(p,1,[(0,Q(1,4)),(0,1),(0,W0)])
    print('P7 after rescaling: Bernstein lower bound',lower)
    require(lower>0,'tail sign')

def poly_kernel():
    E,M,Y=symbols('e m y')
    e,m,y=[Poly(x,E,M,Y,domain=QQ) for x in (E,M,Y)]
    xp,xm=m+y,m-y
    def A(x): return (1-e*x*Q(1,2))*(1-e*x*Q(1,2)-e**2*Q(1,2))
    def B(x): return 1-e*x+e**2
    def X(x,z):
        return (1-e*x)*(1-e*z*Q(1,2)+e**2*Q(1,2))*(1-e*z*Q(1,2)+e**2)*A(z)*B(x)
    den=(A(xp)*A(xm)*B(xp)*B(xm)*(1+e**2))**2
    num=(X(xp,xm)**2+X(xm,xp)**2)*Q(1,2)-den
    def convert(p,shift):
        require(all(i>=shift and not j%2 for (i,u,j),a in p.terms()),'kernel symmetry')
        return {(i-shift,u,j,0):Q(a) for (i,u,j),a in p.terms()}
    q,p=convert(den,0),convert(num,4)
    require(q[0,0,0,0]==1 and all(k==(0,0,0,0) or k[0]>0 for k in q),'denominator')
    g={}
    residual=dict(p)
    for i in range(K+1):
        gi={key:x for key,x in residual.items() if key[0]==i}
        g.update(gi)
        residual=add(residual,prod(gi,q),-1)
    require(all(k[0]>K for k in residual),'kernel division')
    return g,q,residual

def add(p,q,factor=1):
    out=p.copy()
    for key,v in q.items():
        out[key]=out.get(key,0)+factor*v
        if not out[key]: del out[key]
    return out

def prod(p,q):
    out=defaultdict(int)
    for (i,j,k,l),x in p.items():
        for (a,b,c,d),y in q.items():
            out[i+a,j+b,k+c,l+d]+=x*y
    return {key:z for key,z in out.items() if z}

def bernoulli(m):
    # B_1 = -1/2. B_{m}(x+1)-B_{m}(x) = m x^(m-1).
    b=[Q(1)]
    for j in range(1,m+1):
        b.append(-sum(comb(j+1,k)*x for k,x in enumerate(b))/(j+1))
    return b

def log_poly():
    b=bernoulli(K+2)
    p={}
    for j in range(1,K+2):
        factor=4*(Q(1)-Q(1,2**j))/(j*(j+1))
        for a in range(j):
            for t in range(2,j+2-a,2):
                v=factor*comb(j+1,a)*b[a]*comb(j+1-a,t)
                if v:
                    p[j-1+a,j+1-a-t,0,t]=v
                    p[j-1+a,j+1-a-t,t,0]=-v
    require(p.pop((0,0,0,2))==1 and p.pop((0,0,2,0))==-1,'log leading term')
    return p

def truncated(p,q):
    # Retain degree <= K in e, also return all discarded terms.
    out,drop=defaultdict(int),defaultdict(int)
    for (i,j,k,l),x in p.items():
        for (a,b,c,d),y in q.items():
            u=out if i+a<=K else drop
            u[i+a,j+b,k+c,l+d]+=x*y
    return ({key:z for key,z in h.items() if z} for h in (out,drop))

def make_series():
    g,q,residual=poly_kernel()
    u=log_poly()
    term={(0,0,0,0):Q(1)}
    v=term
    cuts=[]
    for j in range(1,K+1):
        piece,drop=truncated(term,u)
        term={key:x/j for key,x in piece.items()}
        cuts.append(drop)
        v=add(v,term)
    a,drop=truncated(g,v)
    return a,(g,q,residual,u,cuts,v,drop)

def moment(d,b):
    # Y_d=(sum y^d)/(r+1). Coefficients indexed by degree in e.
    # Multiply Y_d by (2s+e). The numerator is
    # [B_{d+1}(s/e+1)-B_{d+1}(-s/e)] e^(d+1)/(d+1).
    require(d%2==0,'moment degree')
    poly=[]
    prev=0
    for i in range(d+2):
        q=Q(2,d+1)*comb(d+1,i)*b[i]*(-1)**i
        prev=(q-prev)/2
        poly.append(prev)
    require(poly.pop()==0,'moment divisibility')
    return poly

def moments(max_degree):
    b=bernoulli(max_degree+2*T+1)
    basic=[moment(d,b) for d in range(0,max_degree+2*T+1,2)]
    out={}
    for k in range(0,max_degree+1,2):
        for t in range(T+1):
            row=[Q(0)]*(k+2*t+1)
            for j in range(t+1):
                c=Q((-1)**j*comb(t,j),factorial(t))
                for i,u in enumerate(basic[k//2+j]):
                    row[i]+=c*u
            for i,v in enumerate(row):
                if v:
                    out[k,i,k+2*t-i]=v
    return clear(out)

def average(poly):
    a,da=clear(poly)
    ms,dm=moments(max(x[2] for x in a))
    lists=defaultdict(list)
    for (k,i,t),x in ms.items():
        lists[k].append((i,t,x))
    total=defaultdict(int)
    for (i,j,k,l),x in a.items():
        require(k%2==0,'even')
        for b,t,v in lists[k]:
            total[i+b,j,l+t]+=x*v
    low,hi={},{}
    for key,w in total.items():
        if w:
            (low if key[0]<=K else hi)[key]=w
    ans=defaultdict(int)
    for (i,j,h),v in low.items():
        # Replace m by s+w.
        for b in range(j+1):
            ans[i,b,h+j-b]+=comb(j,b)*v
    return {k:q for k,q in ans.items() if q},hi,da*dm

def norm(poly,E,M,S,den=1):
    """Bound |p|+|Dp|, D=n*d/dn at fixed c,r,k. Variables e,m,y,s."""
    d0,d1,d2,*d3=map(max,zip(*poly))
    d2+=sum(d3)
    def power(x,d):
        return [x.numerator**i*x.denominator**(d-i) for i in range(d+1)]
    a,b,c=power(E,d0),power(M,d1),power(S,d2)
    den*=2*E.denominator**d0*M.denominator**d1*S.denominator**d2
    total=0
    for key,v in poly.items():
        i,j,k=key[:3]
        if len(key)>3:
            k+=key[3]
        total+=abs(v)*(2+i+j+k)*a[i]*b[j]*c[k]
    return Q(total,den)

def exp_tail(t,length):
    # Tail after powers 0 to length inclusive
    require(0<=t<length+2,'Taylor bound')
    return t**(length+1)/factorial(length+1)/(1-t/(length+2))

def exp_upper(t):
    k=20
    return sum(t**i/factorial(i) for i in range(k+1))+exp_tail(t,k)

def bounds(pack,high,d,S,W):
    # All estimates are made before averaging.
    g,q,residual,u,cuts,v,drop=pack
    M=S+W
    E=E0
    def size(poly):
        z,a=clear(poly)
        return norm(z,E,M,S,a)
    h=E*(M+S)
    require(h<1,'log argument')
    log_error=2*S*S*h**(K+1)*((K+3)/(1-h)+h/(1-h)**2)
    N=size(u)
    exp_error=exp_upper(N+log_error)*log_error+exp_tail(N,K)
    carried=0
    for j,cut in enumerate(cuts,1):
        carried=(carried*N+size(cut))/j
        exp_error+=carried
    qmin=(1-h/2)**4*(1-h/2-E**2/2)**4*(1-h)**4
    require(qmin>0,'kernel denominator')
    gerror=size(residual)*(1/qmin+size(q)/qmin**2)
    Ng,Nv=size(g),size(v)
    basic_error=Ng*exp_error+gerror*(Nv+exp_error)+size(drop)
    core=(1+S*S)*exp_upper(S*S)*basic_error
    base=exp_tail(2*S*S,T)*Ng*Nv
    top=norm(high,E,M,S,d)
    return core,base,top

def local():
    a,pack=make_series()
    p,hi,d=average(a)
    cases=[
        ('negative witness',-1,W0,1,Q(601,500),Q(121,100),Q(1,100000)),
        ('critical derivative',2,0,W0,0,Q(157,125),Q(1,100000)),
        ('eventual positivity',1,0,Q(23,125),0,Q(251,200),Q(1,100000)),
        ('inner interval',1,0,W0,Q(251,200),Q(7,5),Q(1,100000)),
        ('outer interval',1,0,W0,Q(7,5),Q(2),Q(7,100))]
    for name,task,w0,w1,s0,s1,target in cases:
        b=sum(bounds(pack,hi,d,s1,w1))
        require(b<target, ('error',name))
        if task==2:
            poly={k:(2-sum(k))*x for k,x in p.items()}
            den=2*d
        else:
            poly={k:task*x for k,x in p.items()}
            den=d
        lower=bernstein(poly,den,[(0,E0),(w0,w1),(s0,s1)])
        print(name, 'error ceiling =',-(-b*10**10//1),'/ 10^10, polynomial floor =',lower*10**10//1,'/ 10^10')
        require(lower>target,('lower bound',name))

if __name__=='__main__':
    verify_far()
    local()
    print('PASS. All polynomial signs and error bounds verified.')
