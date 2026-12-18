"""Additional cross-check for the finite classification. Requires SymPy.

No generator or code imported from check_*.py. Read only the output data.
Root the covering tree at 0 with spokes 01 and 02. Count internal edges
of down-spin subsets. Expand cos(jt) by the binomial theorem. Compare the
certificates with symbolic determinants and separate real roots by Sturm.
"""
import json
from pathlib import Path
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
import sympy as sy


def verify():
    def must(ok):
        if not ok:
            raise ArithmeticError('independent check failed')
    d=json.loads(Path(__file__).with_name('all_couplings.json').read_bytes())
    s,x,q=sy.symbols("s x q")
    classes=Counter()
    # Vertex number 3*v+a means sheet a above base vertex v.
    for a,b,c,f in product(tuple(permutations(range(3))),repeat=4):
        edges=[]
        for i in range(3):
            edges += [(i,i+3),(i,i+6),(i,a[i]+3),(i,b[i]+6),
                      (i+3,c[i]+6),(i+3,f[i]+6)]
        # Connected components by merging their integer labels.
        names=list(range(9))
        for i,j in edges:
            u,v=names[i],names[j]
            if u!=v:names=[u if t==v else t for t in names]
        if len(set(names))>1:continue
        counts=[[0]*10 for _ in range(5)]
        for j in range(5):
            for neg in combinations(range(9),j):
                internal=sum(i in neg and k in neg for i,k in edges)
                counts[j][9-2*j+internal]+=1
        classes[tuple(map(tuple,counts))]+=1
    must(sum(classes.values())==1250 and len(classes)==25)
    entries=d['entries_ordered_by_decreasing_first_zero_at_q_2']
    must(len(entries)==25)
    direct_cos=[sum((-1)**i*comb(9-2*j,2*i)*(1-x)**i*x**(4-j-i)
                    for i in range(5-j)) for j in range(5)]
    polynomials=[]
    for row in entries:
        sig=tuple(map(tuple,row['spectrum_even_entries']))
        must(classes.pop(sig)==row['number_normalized'])
        pol=sy.Poly(sum(direct_cos[j]*sum(u*s**i for i,u in enumerate(r))
                        for j,r in enumerate(sig)),x,s)
        polynomials.append(pol.as_expr())
        for sample,tag in [(sy.Rational(9,4),'x_at_q_1.5'),(4,'x_at_q_2')]:
            p=sy.Poly(pol.as_expr().subs(s,sample),x)
            a,b=map(sy.Rational,row[tag])
            must(p.count_roots(a,b)==1 and p.count_roots(b,sy.oo)==0)
            must(p.count_roots(0,1)==4)
    must(not classes and len(set(polynomials))==25)
    # Select the unique cubic factor of the first ranked polynomial.
    factors=sy.factor_list(polynomials[0])[1]
    F,=[p for p,m in factors if sy.degree(p,x)==3 and m==1]
    must(sy.Poly(F,x).LC()==64*s**5)
    targets={e['comparison']:p for e,p in zip(entries,polynomials)
             if e['comparison'] in ['H','T','H_prime']}
    must(F.subs(x,sy.Rational(3,4)*(s**2-1)/s**2).cancel() ==
         (-3*(s-1)**3*(s+1)*(s*s+s+3)/s).cancel())
    count=0
    for row,p in zip(entries,polynomials):
        if row['comparison']=='T':continue
        resultant=sy.Poly(sy.resultant(F,p,x),s)
        if row['comparison']=='H':
            expected=-1358954496*s**23*(s-1)**12*(s+1)**4*(s*s+s+3)*(s**3-3*s*s+1)
            must(resultant==sy.Poly(expected,s))
        else:
            shifted=resultant.shift(1)
            a=row['res_C_and_P_coefficients_in_s_minus_1']
            must(sy.Poly.from_list(a[::-1],s)==shifted)
            must(shifted.degree()<=47 and shifted.LC()!=0)
            must(all(c*shifted.LC()>=0 for c in shifted.all_coeffs()))
            count+=1
    must(count==23)
    f=sy.resultant(targets['H'],targets['H_prime'],x)
    must(sy.expand(f+8589934592*s**40*(s-1)**16*(s+1)**8*
                   (3*s**3-27*s*s-3*s+19))==0)
    for t,r in [(q**6-3*q**4+1,'global'),(3*q**6-27*q**4-3*q**2+19,'pairwise')]:
        lo,hi=map(sy.Rational,d[r+'_switch_interval_q'])
        p=sy.Poly(t,q)
        must(p.count_roots(lo,hi)==p.count_roots(1,sy.oo)==1)
    print('PASS   1,250 assignments on a different spanning tree, 25 polynomial groups')
    print('PASS   50 Sturm checks of largest-root brackets and 2 critical intervals')
    print('PASS   23 sign-definite and 2 exceptional symbolic resultant identities')


if __name__=='__main__':
    verify()
