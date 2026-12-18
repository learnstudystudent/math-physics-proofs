"""Every positive coupling on three sheets of the doubled triangle.

Requires only Python 3.10+ and the adjacent check_examples.py.
The parameter here is s=q^2. Shifted resultants are verified exactly by
interpolation at 48 integers (degree at most 4*5+3*9=47). The program
provides finite certificates, not a computerized proof of continuity.
"""
from math import comb
from itertools import product, permutations
from collections import defaultdict
import json
from check_examples import (
    P, I, H, HP, ONE, graph, connected, spectrum, chebyshev, require,
    largest, decimal, DEN
)


def compose(a,b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in I)


def canonical(t):
    return min(tuple(compose(a,compose(b,inv(a))) for b in t) for a in P)


def normalize(p):
    # In order 0->1 (two edges), 1->2 (two), 2->0 (two).
    # b_i maps new sheet indices to old ones at vertex i.
    b=(I,p[0],compose(p[2],p[0]))
    return tuple(compose(inv(b[(j//2+1)%3]),compose(p[j],b[j//2]))
                 for j in (1,3,4,5))


def one_edge():
    return {normalize([a if j==r else I for j in range(6)])
            for a in ((1,2,0),(2,0,1)) for r in range(6)}


def groups():
    out=defaultdict(list)
    for t in product(P,repeat=4):
        if connected(graph(t)):
            out[spectrum(t)].append(t)
    require(len(out)==25,'25 spectra')
    require(set(out[spectrum(ONE)]) == one_edge(), 'all and only single twists')
    require(len({canonical(t) for t in out[spectrum(H)]})==1,'H orbit')
    require(len({canonical(t) for t in out[spectrum(ONE)]})==6,'T orbits')
    return out


def eval_polynomial(a,s,d=1):
    # returns ascending [x^j] of d^9 P(s/d,x), where s/d=q^2.
    y=[0]*5
    for k,row in enumerate(a):
        require(not any(row[1::2]), 'cut of an Eulerian graph')
        w=sum(v*s**j*d**(9-j) for j,v in enumerate(row[::2]))
        for i,v in enumerate(chebyshev(9-2*k)):
            y[i] += w*v
    return y


def cubic(s):
    return [-3*s**5+3*s**4+6*s**3-6*s**2-3*s+3,
            36*s**5-84*s**3+24*s**2+24*s,
            96*s**3-96*s**5,64*s**5]


def poly_eval(p,x):
    return sum(v*x**i for i,v in enumerate(p))


def multiply(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            out[i+j]+=v*w
    return out


def det(a):
    # Fraction-free Gaussian elimination with row pivoting.
    b=[row[:] for row in a]
    n=len(b)
    prev=sign=1
    for i in range(n-1):
        if b[i][i]==0:
            k=next((k for k in range(i+1,n) if b[k][i]),None)
            if k is None:
                return 0
            b[i],b[k]=b[k],b[i]
            sign *= -1
        for r in range(i+1,n):
            m=b[r][i]
            for j in range(i+1,n):
                num=b[r][j]*b[i][i]-m*b[i][j]
                require(num%prev==0, 'inexact Bareiss division')
                b[r][j]=num//prev
            b[r][i]=0
        prev=b[i][i]
    return sign*b[-1][-1]


def res(f,g):
    n,m=len(f)-1,len(g)-1
    matrix=([[0]*i+f[::-1]+[0]*(m-i-1) for i in range(m)] +
            [[0]*i+g[::-1]+[0]*(n-i-1) for i in range(n)])
    return det(matrix)


def interpolate(values):
    # Use integral coefficients of the falling factorials, convert to powers.
    p=[0]*len(values)
    diff=values[:]
    base=[1]
    fac=1
    for i in range(len(p)):
        require(diff[0]%fac==0, 'non-integral polynomial')
        for j,v in enumerate(base):
            p[j]+=v*(diff[0]//fac)
        diff=[b-a for a,b in zip(diff,diff[1:])]
        base=multiply(base,[-i,1])
        fac*=i+1
    require(all(poly_eval(p,i)==v for i,v in enumerate(values)),'interpolation')
    return p


def certify():
    G=groups()
    a0,ah,ap=map(spectrum,[ONE,H,HP])
    # P_T has s-degree <=9.  For C(s,w) multiply by (4s^2)^3.
    # Both sides are then polynomials of degree <=11, so 12 points suffice.
    for s in range(1,13):
        require(eval_polynomial(a0,s)==multiply([3-3*s*s,4*s*s],[s*s*v for v in cubic(s)]),
                'T factorization')
        den=4*s*s
        num=3*(s*s-1)
        require(sum(v*num**j*den**(3-j) for j,v in enumerate(cubic(s))) ==
                -192*(s-1)**3*(s+1)*(s*s+s+3)*s**5, 'sign at linear root')
    entries=[]
    for a,ts in G.items():
        b=largest(eval_polynomial(a,9,4))
        c=largest(eval_polynomial(a,4))
        entry={'representative':ts[0],'number_normalized':len(ts),
               'classes_over_fixed_base':len({canonical(t) for t in ts}),
               'spectrum_even_entries':[row[::2] for row in a],
               'x_at_q_1.5':list(map(decimal,b)), 'x_at_q_2':list(map(decimal,c))}
        if a==a0:
            entry['comparison']='T'
        elif a==ah:
            entry['comparison']='H'
            # Explicit factorization. Degree of both sides <= 47.
            for s in range(1,49):
                r=res(cubic(s),eval_polynomial(a,s))
                require(r==-1358954496*s**23*(s-1)**12*(s+1)**4*(s*s+s+3)*(s**3-3*s*s+1),
                        'exceptional resultant')
            require(9**3-3*9**2*4+4**3 < 0 < 4**3-3*4**2+1, 'q* location')
        else:
            entry['comparison']='H_prime' if a==ap else 'other'
            vals=[res(cubic(s),eval_polynomial(a,s)) for s in range(1,49)]
            p=interpolate(vals)
            require(any(p) and (min(p)>=0 or max(p)<=0), 'mixed sign resultant')
            entry['res_C_and_P_coefficients_in_s_minus_1']=p
        entries.append(entry)
    entries.sort(key=lambda x:x['x_at_q_2'])
    require(entries[0]['comparison']=='T' and entries[1]['comparison']=='H','q=2 comparison')
    ordered=sorted(entries,key=lambda x:x['x_at_q_1.5'])
    require(ordered[0]['comparison']=='H' and ordered[1]['comparison']=='T','q=3/2 comparison')
    for data,key in [(entries,'x_at_q_2'),(ordered,'x_at_q_1.5')]:
        require(all(a[key][1]<=b[key][0] for a,b in zip(data,data[1:])),'disjoint brackets')
    require(sum(e['number_normalized'] for e in entries)==1250,'normalizations')
    n=sum(e['classes_over_fixed_base'] for e in entries)
    # Exact isolation in q using rational endpoints.
    def interval(a,b,c,d,scale=10**13):
        def sign(num):
            return a*num**6 + b*num**4*scale**2 + c*num**2*scale**4 + d*scale**6
        lo,hi=scale,5*scale
        require(sign(lo)<0<sign(hi),'sign bracket')
        while hi>lo+1:
            mid=(hi+lo)//2
            if sign(mid)>0:hi=mid
            else:lo=mid
        require(sign(lo)<0<sign(hi),'strict isolation')
        return [f'{v//scale}.{v%scale:013d}' for v in [lo,hi]]
    # Optional second independent characterization of the pairwise crossing.
    # The product for two quartics has degree <= 8*9 in s.
    for s in range(1,74):
        require(res(eval_polynomial(ap,s),eval_polynomial(ah,s))==
            -8589934592*s**40*(s-1)**16*(s+1)**8*(3*s**3-27*s**2-3*s+19),
            'pairwise resultant')
    return {'parameter':'s=q^2','gauge_fixed_assignments':1250,
            'connected_classes_over_identity':n,'polynomial_groups':len(G),
            'uniform_sign_resultants':sum('res_C_and_P_coefficients_in_s_minus_1' in e for e in entries),
            'global_switch_interval_q':interval(1,-3,0,1),
            'pairwise_switch_interval_q':interval(3,-27,-3,19),
            'entries_ordered_by_decreasing_first_zero_at_q_2':entries}


if __name__=='__main__':
    print(json.dumps(certify(),indent=2))
