"""Audit the 2000 exact thresholds and every list of last negative deficits.

Python >=3.10, standard library only, no imports from the generators. We use
the two-candidate and localization theorems, and the manuscript's enclosures.
An independent implementation evaluates the UNSQUARED rows by one-sided
rounding. For c<=11 a Newton forward-difference tail test replaces localization.
The last (approximate, plotted) column is immaterial to the integer tests.
"""
import csv
from pathlib import Path
from math import isqrt,ceil,floor
from fractions import Fraction as Q
from collections import Counter

def check(ok,why):
    if not ok: raise ArithmeticError(str(why))

A=Q('29.32366939447802213')
B=Q('-4.42934974615489347')
s=Q('1.22204365466972547529629662')
U=10**22

def tail_value(n,b,r):
    # Direct expression for the polynomial 240(D0^2 M4+N0), from Section 2.
    a=b-r
    d=a+b
    h=Q(d,2)
    D=(n+a-1)*(b+1)
    I=a*(n+b)*(n+b+1)*(n+b+2)
    O=D*(n+a)*(n+a+1)
    K=a*(b+1)*(a+b+3*n+1)-n**3+n
    N=2*h*n*n*K*(I+O)-4*(n+1)*(n+h)*a*a*(n+b)**2*D**2
    c4=2*(8*n*n+8*n+1)*h+4*n*(4*n*n+5*n+1)
    c2=-2*(8*h**3*n+2*h**3+10*h*h*n*n+4*h*h*n-h*n*n-2*n**4-2*n**3)
    c0=h**3*(n+h)**2*2
    M=c4*r*(r+2)*(3*r*r+6*r-4)/240+c2*r*(r+2)/12+c0
    return 240*(D*D*M+N)

def newton_tail(n,b,k):
    # Forward differences update all integer arguments from k through b.
    # We need no sign restriction at arguments larger than b.
    v=[tail_value(n,b,k+j) for j in range(9)]
    dif=[]
    for level in range(8):
        check(v[0].denominator==1,'cleared tail')
        dif.append(int(v[0]))
        v=[a-b for b,a in zip(v,v[1:])]
    check(v==[0],'seventh-degree polynomial')
    for j in range(k,b+1):
        if dif[0]<=0: return False
        for t in range(7):dif[t]+=dif[t+1]
    return True

def positions(n,b,c,last):
    if c<=11:
        k=min(b+1,5*isqrt(n)+5)
        if k<=b and not newton_tail(n,b,k): k=b+1
        return range(k)
    z=isqrt(U*U*n)
    width=Q(1) if last else Q(3,4)
    l=2*s*z/U-Q(117,50)-width
    u=2*(s+Q(1,10**26))*(z+1)/U-Q(117,50)+width
    check(u-l-2*width<Q(1,10**6),'position')
    return range(ceil(l),floor(u)+1)

def one_row(n,b,rmax,S):
    # q_j tracks S 2^j binom(n+b-j,n)/binom(n+b,n) within [q_j,q_j+j].
    # Since 0<=2(b-j)/(n+b-j)<=1 for j>=0, each floor adds at most
    # one unit of absolute error. Store the squares of the lower endpoints.
    q=S
    row=[q*q]
    for j in range(rmax):
        q=q*(2*(b-j))//(n+b-j)
        row.append(q*q)
    return row

def negative(c,b,last):
    n=b+c
    pos=positions(n,b,c,last)
    check(pos and min(pos)>=0 and max(pos)<=b,'valid deficits')
    # B(n-1,b-1)B(n+1,b+1)/B(n,b)^2, using B(n,b)=binom(n+b,n).
    a=n*b
    v=n+b
    outer=(a*(v+2)*(v+1))**2
    middle=((a+v+1)*v*(v-1))**2
    for prec in [103,255,2048,16384]:
        S=1<<prec
        l,m,h=(one_row(n+t,b+t,max(pos),S) for t in (-1,0,1))
        neg=[]
        for r in pos:
            # Two products of unsquared factors on each side of j+(r-j).
            # The four-factor product has error <=2r*S^3 by telescoping.
            err=(2*r*(r+1))<<(3*prec)
            lhs=sum(l[j]*h[r-j] for j in range(r+1))
            rhs=2*sum(m[j]*m[r-j] for j in range((r+1)//2))
            if r%2==0: rhs+=m[r//2]*m[r//2]
            if outer*(lhs+err)<middle*rhs: neg.append(r)
            elif outer*lhs<=middle*(rhs+err): break
        else:
            return neg
    raise ArithmeticError(('inconclusive',c,b,r))

def main():
    data=Path(__file__).with_name('last-2000.csv')
    with data.open(encoding='utf-8',newline='') as f: rows=list(csv.reader(f))[1:]
    check(len(rows)==2000,'length')
    both=set()
    hist=Counter()
    for c,(k,b,r,_) in enumerate(rows,1):
        check(int(k)==c,'shift')
        b=int(b)
        claimed=list(map(int,r.split()))
        lo=A*c*c+(B-Q(1,10**17))*c
        hi=(A+Q(1,10**17))*c*c+B*c
        lower=floor(lo-Q(9,8))+1
        upper=ceil(hi-Q(3,10))
        check(lower<=b<=upper and upper-lower<=1,('threshold bracket',c,b))
        neg=negative(c,b-1,True)
        check(neg==claimed and len(neg) in [1,2],('last negative',c,neg,claimed))
        if b<upper or c<=11:
            check(negative(c,b,False)==[],('passing',c,b))
            hist['direct']+=1
        else: hist['upper bound']+=1
        if len(neg)==2:
            check(neg[1]-neg[0]==1,('adjacency',c))
            both.add(c)
        if c in (11,45,100,250,500,1000,1500,2000):
            print('PASS  Audited through',c,'double negatives',len(both),flush=True)
    pairs={k:[c for c in sorted(both) if c+k in both] for k in (1,2,6)}
    check(len(both)==339 and [len(v) for v in pairs.values()]==[13,0,0],'frequencies')
    print('Passing rows by method',dict(hist))
    print('First indices of pairs by lag',pairs)
    print('PASS  All 2000 threshold and last-failure entries checked independently.')
if __name__=='__main__': main()
