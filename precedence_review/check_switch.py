"""Independent finite checks of the switch identity. Python 3.10+, no packages.

Although the theorem uses real t, its local decomposition uses only Laurent
polynomials.  This file evaluates the spin sum and the two open paths in
Z[q,q^-1,z,z^-1], z=e^(it), without matrix powers or trigonometry.  It also
evaluates direct spin sums at the analytic first zero of the unswitched
cycle. Floating point results are illustrative only.
"""
import json
from collections import Counter
from itertools import product
from math import acos, cos, pi, sin, sqrt


def brute(n,l):
    e=[(i,(i+1)%n) for i in range(n)]*2
    ep=e.copy()
    ep.remove((0,1))
    ep.remove((l,l+1))
    ep.extend([(0,l+1),(l,1)])
    before,after=Counter(),Counter()
    for sig in product((-1,1),repeat=n):
        mag=sum(sig)
        for g,w in [(e,before),(ep,after)]:
            energy=sum(sig[a]*sig[b] for a,b in g)
            if energy%2:
                raise ArithmeticError('non-integral q exponent')
            w[energy//2,mag]+=1
    return before,after


def open_path(r,a,b):
    # An r-edge doubled path from a to b carries half a field at each end.
    p=Counter()
    for y in product((-1,1),repeat=r-1):
        sig=(a,)+y+(b,)
        p[sum(i*j for i,j in zip(sig,sig[1:])),sum(y)+(a+b)//2]+=1
    return p


def decomposition(n,l):
    p=Counter()
    for a,b in product((-1,1),repeat=2):
        u=open_path(l-1,b,-a)
        v=open_path(n-l-1,-b,a)
        for (e,i),w in u.items():
            for (f,j),z in v.items():
                p[e+f,i+j]+=w*z
                p[e+f+2*a*b,i+j]-=w*z
    return p


def evaluate(w,q,t):
    import math
    return math.fsum(c*q**e*cos(k*t) for (e,k),c in w.items())


def critical(n,l):
    x=pi/n
    return sqrt((cos(x)-sin(x)/sin(l*x))/(2*sin(x/2)**2))


def evaluate_t0(q,n):
    return acos(sqrt(1-q**-4)*cos(pi/(2*n)))


def verify():
    exact=0
    numeric=0
    maxerr=0
    for n in range(8,16):
        for l in range(2,n//2+1):
            pre,post=brute(n,l)
            diff=post.copy()
            diff.subtract(pre)
            if diff!=decomposition(n,l):
                raise ArithmeticError(('Laurent identity',n,l))
            exact+=1
            q0=critical(n,l)
            if not q0>1 or not evaluate_t0(q0,n)<pi/n:
                raise ArithmeticError('monotonicity interval')
            for q in ((q0+1)/2,q0,2*q0):
                t0=evaluate_t0(q,n)
                x=pi/n
                gap=sin(l*x)*(q*q-q0*q0)/(q*q+1)
                scale=2*(1-q**-2)*(q*q-q**-2)**((n-2)/2)
                err=max(abs(evaluate(pre,q,t0)/scale),abs(evaluate(post,q,t0)/scale-gap))
                if not err < 1.e-9:
                    raise ArithmeticError((n,l,q,err))
                maxerr=max(err,maxerr)
                numeric+=1
    return {'integer_Laurent_identities':exact, 'lengths_inclusive':[8,15],
            'checks_with_floating_trigonometry':numeric, 'max_abs_scaled_error':maxerr,
            'q_3_1':critical(9,3),
            'm480':[{'k':k,'q_star_over_m':critical(1440,3*k)/480,
                     'limit':sqrt(18-6/k)/pi} for k in [1,2,5]]}


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
