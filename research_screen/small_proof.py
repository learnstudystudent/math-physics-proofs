"""Classify temperature dependence of the maximum for all connected simple
cubic bases on at most ten vertices. This extension treats 4, 6 and 10.
The order-8 check is fixed_coupling.py. No sampled or floating inputs.

By default recompute every counting polynomial in memory. The optional
--tables path supports quick development with small_tables.py output.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from itertools import zip_longest
from math import comb
from functools import lru_cache
import gzip,json
from check_constants import require
from small_tables import path,compute
from small_bases import catalog
from small_bounds import bound
from cube_bound import transform,dpower,product

# (u numerator, denominator, separator times 10^6, unique winner)
SWITCH={
    1:[(1,10,98500,"000330"),(17,20,3080,"001220")],
    15:[(1,10,91000,"003003"),(3,5,3500,"000003")],
    17:[(1,10,91000,"000340"),(3,5,3500,"000030")]
}
H10=[0,14500,14504,14711,14485,14176,14300,14141,14183,14038,14018,14260,14004,14000,0,13820,0,13808,13700]


def cutoff(n,k):
    if n==4:return 15230,(10,32,40,4)
    if n==6:return (14684 if k==1 else 14341),(10,34,80,48)
    if k in (2,3,5):D=(10,33,82,335)
    elif k==4:D=(10,34,80,300)
    elif k in (6,10,12):D=(10,36,99,275)
    elif k in (7,9):D=(10,36,95,260)
    elif k==8:D=(10,36,103,230)
    else:D=(10,37,107,240)
    return H10[k-1],D


@lru_cache(maxsize=None)
def dp(D,m):
    return dpower(m,D)


@lru_cache(maxsize=24)
def weights(N):
    return [[comb(N-j,k-j) for j in range(k+1)] for k in range(N+1)]


def homogeneous(f,h,D,N):
    d=len(f)-1
    out=[]
    for j,row in enumerate(f):
        base=product(row,dp(D,d-j))
        require(len(base)<=N+1,"sufficient degree")
        fac=(-D[0]*h)**j*100000**(d-j)
        out.append([fac*sum(x*y for x,y in zip(base,w)) for w in weights(N)])
    # Sum y^j (1+y)^(d-j) times the j-th row, via a Pascal sweep.
    for k in range(d):
        for j in range(k,-1,-1):
            out[j+1]=[a+b for a,b in zip(out[j],out[j+1])]
    return out


def at_fixed_u(rows,p,q,s):
    # Substitute u=p/q and x=sy/(10^6(1+y)). Zero coefficient order d
    # represents the sign at the cutoff, lower orders bound the interior.
    d=len(rows)-1
    a=[]
    for j,row in enumerate(rows):
        t=sum(v*p**k*q**(3*d-k) for k,v in enumerate(row))
        a.append(t*(-s)**j*1000000**(d-j))
    return [sum(comb(d-j,k-j)*a[j] for j in range(k+1)) for k in range(d+1)]


def analyze(e):
    n,j,w,rows=e['n'],e['id'],e['w'],e['rows']
    d=3*n//2
    if n==10 and j in SWITCH:
        winners=[]
        for p,q,s,best in SWITCH[j]:
            require(best in rows,"witness exists")
            for key,t in rows.items():
                v=at_fixed_u(t,p,q,s)
                require((min(v)>0 if key==best else v[-1]<0),("separator",j,key,best))
            winners.append(best)
        require(len(set(winners))==2,"winner switch")
        return n,j,len(rows),"switch",','.join(winners),0,0,0,[]
    h,D=cutoff(n,j)
    require(h>0 and min(D)>0,"positive upper bound")
    N=5*d
    W=rows[w]
    anchor=homogeneous(W,h,D,N)
    require(max(anchor[-1])<0,("winner sign",j))
    bad=[]
    positive=zero=0
    for k,v in rows.items():
        if k==w:continue
        dif=[[x-y for x,y in zip_longest(r,t,fillvalue=0)] for r,t in zip(W,v)]
        bands=homogeneous(dif,h,D,N+4)
        coeff=[100*x+y for r,t in zip(bands,anchor) for x,y in zip(r,t+[0]*4)]
        require(len(coeff)==(d+1)*(N+5) and coeff[0]>0,"cleared size")
        if min(coeff)<0:
            neg=[i for i,t in enumerate(coeff) if t<0]
            bad.append((k,len(neg),divmod(neg[0],N+5),divmod(neg[-1],N+5)))
        positive+=sum(x>0 for x in coeff)
        zero+=coeff.count(0)
    return n,j,len(rows),"fixed",w,positive,zero,len(bad),bad[:3]


def examine(arg):
    folder,g=arg
    if folder:
        data=json.loads(gzip.decompress(path(folder,g.n,g.key).read_bytes()))
        require((g.n,g.key)==(data['n'],data['id']),"index")
    else:data=compute(g)
    return analyze(data),bound(data)


def run(workers,folder=None):
    print("Mode:", "cached tables (assume counts)" if folder else "fresh graphs and coefficient tables",flush=True)
    graphs=[G for n in (4,6,10) for G in catalog(n)]
    require(len(graphs)==22,"small base catalogue")
    total=pos=zero=bad=changes=flag=0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        extrema=[]
        for result,ratio_bounds in pool.map(examine,[(folder,g) for g in graphs]):
            print(*result,flush=True)
            print("roots",*ratio_bounds,flush=True)
            extrema.append((ratio_bounds[5],ratio_bounds[0],ratio_bounds[1]))
            n,k,num,outcome,code,good,z,count,errors=result
            total+=num;pos+=good;zero+=z;bad+=count
            if outcome=="switch":
                changes+=1
                flag+=num
    print("Class totals",total,"switching bases",changes,"switching classes",flag)
    print("Joint signs",pos,"positive",zero,"zero",bad,"failed comparisons")
    require(total==29046 and changes==3 and bad==0,"incomplete classification")
    require(max(extrema)[1:]==(10,4),"unexpected extremal base")
    print("largest non-eight supremum numerator, scale 10^20",max(extrema)[0])
    print("PASS: all 4, 6 and 10 vertex types. See fixed_coupling.py for order eight.")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--tables",help="use supplied tables instead of regenerating (not an independent proof)")
    opts=parser.parse_args()
    run(opts.workers,opts.tables)
