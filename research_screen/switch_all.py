"""Exhaust every connected 3-lift of the 12-vertex counterexample.

This independent computation proves that NO fixed cover maximizes the
first zero at all couplings. Enumerates wires and does exact sign tests.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from collections import Counter
from pathlib import Path
from switch_graph import (tree_score, POINTS, P, M, INV, TR, FREE, SWAP, orbit,
                          norm_edge, A, B, edges, cleared, before, S, table)
from check_constants import require


def action(k):
    d=dict.fromkeys(TR,0)
    d.update(dict(zip(FREE,k)))
    d.update({(v,u):INV[z] for (u,v),z in list(d.items())})
    for p in (tuple(range(12)),SWAP):
        for h in range(6):
            f=[h]*12
            for a,b in TR:
                f[b]=M[f[a]][d[p[a],p[b]]]
            code=tuple(M[M[f[a]][d[p[a],p[b]]]][INV[f[b]]] for a,b in FREE)
            yield code,[3*p[a]+P[f[a]][i] for a in range(12) for i in range(3)]


def reps():
    # Membership criterion by transitivity. A subgroup of S3 fails
    # transitivity if and only if it fixes a common sheet.
    used=set()
    orders=[]
    for k in product(range(6),repeat=7):
        if k in used or any(all(P[g][i]==i for g in k) for i in range(3)): continue
        copies=set()
        E={tuple(sorted(e)) for e in edges(k)}
        for v,f in action(k):
            if v in copies: continue
            require(len(set(f))==36 and
                    {tuple(sorted((f[a],f[b]))) for a,b in edges(v)}==E,"edge bijection")
            copies.add(v)
        require(k in copies and not used.intersection(copies) and copies==orbit(k),"orbits")
        used.update(copies)
        orders.append((k,len(copies)))
    require(len(used)==6**7-(3*2**7-2),"transitive coverage")
    print("PASS: checked",len(used),"connected assignments in",len(orders),"classes",
          sorted(Counter(m for _,m in orders).items()),flush=True)
    return orders


def test_one(obj):
    key,mult=obj
    f,width=table(edges(key))
    signs=[]
    for p,q,s,e in POINTS:
        vals=before(cleared(f,p,q),s,S)
        if min(vals)>0:flag='W'
        elif vals[-1]<0:flag='L'
        else:flag='?'
        signs.append(flag)
    return key,mult,width,''.join(signs)


def test(workers):
    tree_score()
    order=reps()
    winners=[min(orbit(norm_edge(e))) for p,q,s,e in POINTS]
    print("expected representatives",winners,flush=True)
    known=Counter()
    exceptional=[]
    peak=0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index,(key,mult,width,flags) in enumerate(pool.map(test_one,order,chunksize=16),1):
            peak=max(peak,width)
            expected=''.join('W' if v==key else 'L' for v in winners)
            if expected!=flags:
                exceptional.append((key,expected,flags))
                if len(exceptional)<=8:print("inspect",key,expected,flags,flush=True)
            known[flags]+=1
            if index%2500==0:print("tested",index,"exceptional",len(exceptional),flush=True)
    print("outcomes",sorted(known.items()),"peak",peak,flush=True)
    require(not exceptional,("inconclusive",len(exceptional),exceptional[:5]))
    require(len(known)==3 and known["WLW"]==known["LWL"]==1,"unique winners")
    print("PASS: three rational separators prove a change of the global maximizing class twice.")


if __name__=="__main__":
    c=ArgumentParser(description=__doc__)
    c.add_argument("--workers",type=int,default=4)
    test(c.parse_args().workers)
