"""Optional numerical cross-check, not a proof. No research modules imported.
The kernel uses a gamma continuation of the *unexpanded* exact expression.
A symmetric small step isolates the first two corrections to the mean.
"""
import mpmath as m
import re
from pathlib import Path
m.mp.dps=180
def H(t):
    return m.exp(t*t)*m.sqrt(m.pi)*m.erf(t)/(2*t)
def boundary(x):
    return m.sqrt((1+H(x))/2)-x
s=m.findroot(lambda z:m.diff(boundary,z), (m.mpf('1.15'),m.mpf('1.32')))
alpha=boundary(s)
def F(s,w):return (1+H(s))/2-(s+w)**2
nodes,weights=m.gauss_quadrature(62,'legendre')
xs=list(zip([(x+1)/2 for x in nodes],[t/2 for t in weights]))
def raw(s,w,e):
    n=1/e**2
    def coefficient(i):
        return m.loggamma(n+i+1)-m.loggamma(i+1)
    def L(i):return n*i/((n+i)*(n+i-1))
    def R(i):return (n+i+1)*(n+i+2)/((n+1)*(i+1))
    a=n-(w+2*s)/e
    b=n-w/e
    z=coefficient(a)+coefficient(b)
    def phi(y):
        i=n-(w+s+y)/e
        j=n-(w+s-y)/e
        v=m.exp(2*(coefficient(i)+coefficient(j)-z))
        return v*n*n*(((L(i)*R(j))**2+(L(j)*R(i))**2)/2-1)
    total=sum(t*phi(x*s) for x,t in xs)
    dy=m.mpf('1e-16')
    end=(phi(s+dy)-phi(s-dy))/(2*dy)
    return (s*total+e*phi(s)/2+e*e*end/12)/(s+e/2)
h=m.mpf('1e-16')
e=m.mpf('1e-17')
def P(s,w):
    return (raw(s,w,e)-raw(s,w,-e))/(2*e)
Q=(raw(s,alpha,e)+raw(s,alpha,-e)-2*F(s,alpha))/(2*e**2)
Ps=(P(s+h,alpha)-P(s-h,alpha))/(2*h)
Pw=(P(s,alpha+h)-P(s,alpha-h))/(2*h)
p=P(s,alpha)
beta=p/(2*(s+alpha))
K=m.diff(lambda x:F(x,alpha),s,2)/2
A=1/alpha**2
B=-1-2*beta*A
J=Ps-2*beta
D=Q+beta*Pw-beta**2
slope=alpha*(s+alpha)
v=A*beta**2-(D-J**2/(4*K))/slope
v2=K/(4*slope)
shift=-2*s*beta/alpha-J/K
answers={'s*':s,'alpha*':alpha,'H*':H(s),'A':A,'rho':2*s/alpha,'P*':p,'beta':beta,'B':B,'Q*':Q,'K':K,'J':J,'D':D,'slope':slope,'v':v,'v2':v2,'shift':shift}
bounds=(Path(__file__).resolve().parents[1]/'research_screen'/'constants.txt').read_text(encoding='utf-8-sig')
print('Direct gamma kernel and Gauss-Legendre numerical consistency check. No interval guarantee.')
for key,val in answers.items():
    pattern=r'^'+re.escape(key)+r'\s+\[([^,]+), ([^\]]+)\]'
    a,b=map(m.mpf,re.search(pattern,bounds,re.MULTILINE).groups())
    print(key,m.nstr(val,34),a<val<b,flush=True)
    if not a<val<b:raise ValueError(key)
print("PASS: all 16 independently evaluated values fall inside the reported intervals.")
