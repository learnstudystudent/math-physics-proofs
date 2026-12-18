"""Offline comparison checks for two claims used in the priority review.

Python 3.10+, standard library.  Writes JSON to stdout.  Does not use code
from the manuscripts.  Uses integer arithmetic for every sign decision.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb
import json


def require(cond, detail):
    if not cond:
        raise ArithmeticError(detail)


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x*y
    return out


def difference(c, b):
    def row(r):
        return [comb(r + c + j, j)**2 for j in range(r + 1)]
    return [a - z for a, z in zip(convolution(row(b - 1), row(b + 1)),
                                   convolution(row(b), row(b)))]


def scalar_check():
    d = difference(1, 24)
    require([i for i,v in enumerate(d) if v < 0] == [38], 'negative index')
    x, y, z = d[37:40]
    gap = 4*x*z - y*y
    require(x > 0 and z > 0 and gap > 0, 'positive quadratic')
    require(d[0] == 0 and min(difference(1,25)[1:]) > 0, 'adjacent row')
    # Factor terms 37..39 as q^37 (x + y q + z q^2). All others >= 0.
    def diagonal(n):
        return [comb(n+k,k)**4 for k in range(3)]
    m4=convolution(diagonal(22),diagonal(24))[2]-convolution(diagonal(23),diagonal(23))[2]
    require(m4==-2999950, 'fourth power diagonal')
    return {'diagonal_m4_n23_q2':m4, 'c': 1, 'b': 24, 'n': 25, 'only_negative_index': 38,
            'coefficients_37_38_39': [x,y,z], '4xz-y^2':gap,
            'at_q=1': sum(d), 'first_row_tested_after_24': 25,
            'coefficients_1_to_50_at_b25_strictly_positive':True}


# For a doubled triangle, fix one lift each of 0-->1, 1-->2 by sheet
# relabeling.  The four remaining base edges are labeled individually.
I = (0,1,2)
P = tuple(permutations(I))
CYCLE = (1,2,0)
SWAP = (1,0,2)
H = (I,I,CYCLE,CYCLE)
HP = (SWAP,I,CYCLE,CYCLE)
ONE = (I,I,I,CYCLE)
LABELS = {'H':H, 'H_prime':HP, 'one_twist':ONE}
# A vertex has integer name 3*s+v with sheet s and base point v.
def edges(v, p):
    return [(3*s+v,3*p[s]+(v+1)%3) for s in I]


def graph(t):
    a,b,c,d = t
    return edges(0,I)+edges(1,I)+edges(0,a)+edges(1,b)+edges(2,c)+edges(2,d)


def connected(e):
    seen={0}
    while True:
        new = seen | {i for i,j in e if j in seen} | {j for i,j in e if i in seen}
        if new == seen:
            return len(new) == 9
        seen = new


def spectrum(t):
    # Pair opposite spins: it suffices to enumerate the configurations
    # with at most four down spins, each paired with its complement.
    e = graph(t)
    counts=[[0]*19 for _ in range(5)]
    for mask in range(1<<9):
        r = mask.bit_count()
        if r <= 4:
            same = sum(1 ^ (((mask >> i) ^ (mask >> j)) & 1) for i,j in e)
            counts[r][same]+=1
    require([sum(y) for y in counts] == [comb(9,i) for i in range(5)], 'spins')
    return tuple(map(tuple,counts))


def chebyshev(m):
    # Coefficients (low to high) of T_m(sqrt x)/sqrt x for odd m.
    a,b = [1],[0,1]
    for _ in range(1,m):
        y = [0] + [2*x for x in b]
        for j,z in enumerate(a):
            y[j] -= z
        a,b = b,y
    require(not any(b[0::2]), 'odd symmetry')
    return b[1::2]


def polynomial(s, q):
    # Z(t) = 2 exp(-18J) cos(t) P(cos(t)^2); q=exp(2J).
    coeff=[0]*5
    for r,counts in enumerate(s):
        weight=sum(n*q**j for j,n in enumerate(counts))
        for i,v in enumerate(chebyshev(9-2*r)):
            coeff[i]+=weight*v
    require(coeff[-1]>0 and sum(coeff)>0,'endpoints')
    return tuple(coeff)


DEN=10**14
def translate(p, a):
    # Coefficients of the polynomial DEN^4 P((a+y)/DEN).
    return [sum(comb(i,k)*v*a**(i-k)*DEN**(4-i) for i,v in enumerate(p) if i>=k)
            for k in range(5)]


def largest(p):
    # Candidate generation by bisection. The final two exact inequalities,
    # independent of how they were found, certify the bracket for max root.
    l,r=0,DEN
    while r-l>1:
        m=(l+r)//2
        if min(translate(p,m))>0:
            r=m
        else:
            l=m
    require(0<l<r<DEN and translate(p,l)[0]<0 and min(translate(p,r))>0,
            ('largest-root sign certificate',p,l,r))
    return l,r


def decimal(num):
    return '0.' + str(num).zfill(14)


def covers():
    # H is C9 with each edge doubled. H' swaps the indicated ends of two edges.
    target=Counter(tuple(sorted((i,(i+1)%9))) for i in range(9) for _ in (1,2))
    require(target==Counter(tuple(sorted(t)) for t in graph(H)),'H')
    for e in [(0,1),(3,4)]:target[e]-=1
    for e in [(0,4),(1,3)]:target[e]+=1
    require(target==Counter(tuple(sorted(t)) for t in graph(HP)),'H prime')
    groups=defaultdict(list)
    for t in product(P, repeat=4):
        # On three sheets nontransitivity is equivalent to a common fixed point.
        transitive = all(any(a[j]!=j for a in t) for j in I)
        require(transitive==connected(graph(t)),'connectivity')
        if transitive:
            groups[spectrum(t)].append(t)
    total=sum(map(len,groups.values()))
    require(total == 6**4 - 1 - 3*(2**4-1) == 1250,'count')
    out = {'normalized_connected_assignments':total,'joint_spectra':len(groups),
           'assignments_are_not_isomorphism_classes':True,
           'root_variable':'x=cos(t)^2, smaller largest root wins',
           'polynomial_order':'constant to x^4', 'samples':{}}
    for q in (2,5):
        by_poly=defaultdict(list)
        for s,ts in groups.items():
            by_poly[polynomial(s,q)].extend(ts)
        records=[]
        for p,ts in by_poly.items():
            l,r=largest(p)
            records.append((l,r,p,ts))
        records.sort()
        require(all(i[1] <= j[0] for i,j in zip(records,records[1:])), 'distinct intervals')
        details={}
        tb=[]
        for rank,(l,r,p,ts) in enumerate(records,1):
            item={'rank_among_polynomials':rank,'number_of_assignments':len(ts),
                  'largest_root_bracket':[decimal(l),decimal(r)],'polynomial':p,
                  'labels':[k for k,t in LABELS.items() if t in ts]}
            tb.append(item)
            for label in item['labels']:details[label]=item
        require(len(details)==3, 'distinguished lifts')
        require((details['H']['rank_among_polynomials']<details['H_prime']['rank_among_polynomials'])==(q==2),'OP sign')
        out['samples'][q]={'distinct_polynomials':len(by_poly),'selected':details,
            'maximizing_assignments':records[0][3],'all_brackets':tb}
    return out


if __name__=='__main__':
    print(json.dumps({'scalar':scalar_check(), 'covers':covers()},indent=2))
