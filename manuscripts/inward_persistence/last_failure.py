"""Last failure and limiting fluctuation checks, all sign tests exact.

Python 3.10+, standard library only. The frequency computation is illustrative.
Use --limit 1000 for a larger sample. The default is 100. Spectrum of
negative indices for every 1<=c<=11 and uniform analytical constants are
part of the proof. Larger individual counts use the proved localization.
"""
import argparse
from math import isqrt,ceil,floor
from fractions import Fraction as Q
from collections import Counter
from finite import seq,ratio,tail_ok,require
from threshold import threshold,coefficient,profile,SMALL
from lattice import profiles,enclosures,SCALE


def prove_constants():
    d=enclosures(profiles())
    a,b,v2=d['alpha'],d['beta'],d['v2']
    x,h=Q(21,100),Q(1,64)
    lo,hi=Q(a.lo,SCALE),Q(a.hi,SCALE)
    require(2*lo*x > Q(b.hi,SCALE)**2+Q(17,8)*hi**2,'last row upper path')
    require(hi+Q(b.hi,SCALE)*h+x*h*h<Q('.1858'),'last row domain')
    require(144*Q(d['A'].lo,SCALE)+12*(1+Q(d['B'].lo,SCALE))-Q(17,8)>4096,'last row start')
    require(24*Q(d['A'].lo,SCALE)+1+Q(d['B'].lo,SCALE)>0,'increasing')
    rem=Q('.004')-3*(x-Q('.037'))-Q('.05')/2+Q('4.66')/8
    require(rem>Q('.000014'),'at most two')
    require(Q('2.97717')*SCALE<v2.lo<v2.hi<Q('2.97718')*SCALE,'curvature')
    pr=1/(2*v2)
    require(Q('.16794447280')*SCALE<pr.lo<=pr.hi<Q('.16794447281')*SCALE,'frequency')
    print('PASS  Last failure constants, off-grid margin =',rem)
    print('      limiting two-negative frequency',pr.show(17))
    print('      limiting mean displacement',(d['v']+Q(1,2)-v2/12).show(17))
    return d


def small(c):
    # Check all deficits not already excluded by the positivity of P_7.
    b=SMALL[c]-1
    n=b+c
    p,q=ratio(n,b)
    k=min(b+1,5*(1+isqrt(n)))
    if k<=b and not tail_ok(c,b,k):
        k=b+1
    vals={(t,s):seq(n+t,b+t,k,s,140) for t in [-1,0,1] for s in [-1,1]}
    def conv(i,j,r,side):
        return sum(x*y for x,y in zip(vals[i,side][:r+1],vals[j,side][r::-1]))
    negative=[]
    for r in range(k):
        upper=p*conv(-1,1,r,1)-q*conv(0,0,r,-1)
        lower=p*conv(-1,1,r,-1)-q*conv(0,0,r,1)
        require(lower<=upper and (upper<0 or lower>0),('undecided',c,r))
        if upper<0:negative.append(r)
    return negative


def localized(c,b,root,scale):
    n=b+c
    sqrt=isqrt(n*scale**2)
    s0,s1=root
    lo=2*s0*sqrt/scale-Q('2.34')
    hi=2*s1*(sqrt+1)/scale-Q('2.34')
    require(hi-lo<Q('.001'),'root enclosure')
    deficits=range(ceil(lo-1),floor(hi+1)+1)
    return [r for r in deficits if coefficient(n,b,r,max(110,4*n.bit_length()+32))[0]<0]


def test_sample(limit,d,output=None):
    hist=Counter()
    sample=[]
    bits=max(64,2*limit.bit_length()+32)
    s0,s1,*_=profile(bits)
    A,B=Q(d['A'].lo+d['A'].hi,2*SCALE),Q(d['B'].lo+d['B'].hi,2*SCALE)
    for c in range(1,limit+1):
        T=threshold(c)[0]
        neg=small(c) if c<=11 else localized(c,T-1,(s0,s1),1<<bits)
        require(1<=len(neg)<=2 and max(neg)-min(neg)<=1,(c,neg))
        if c<=11: print('      c =',c,'negative deficits =',neg)
        hist[len(neg)]+=1
        y=T-c*c*A-c*B
        sample.append((c,T,' '.join(map(str,neg)),f'{float(y):.12f}'))
        if c in (100,250,500,1000,1500,2000) or c==limit:
            print('PASS  c through',c,': one =',hist[1],'two =',hist[2],flush=True)
    if output:
        import csv
        with open(output,'w',encoding='utf-8',newline='') as fn:
            csv.writer(fn,lineterminator='\n').writerows(
                [('shift','threshold','negative_deficits_last_failure','approx_displacement')]+sample)
    return sample

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=100)
    parser.add_argument('--csv',help='optional output for the finite sample')
    args=parser.parse_args()
    require(args.limit>=11,'need all eleven small shifts')
    test_sample(args.limit,prove_constants(),args.csv)
    print('PASS  Last-row check. Frequency limits are proved analytically.')
