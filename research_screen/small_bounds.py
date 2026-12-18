"""Exact sharp tangent-ratio estimates for n=4,6,10. The n=8
estimates are in prove_cubic.py. Use with small_proof.py.
"""
from math import isqrt
from cube_bound import isolate,no_smaller_root,prove
from cubic_graphs import table
from check_constants import require

# n=4, then n=6 types 1-2, then n=10 types 1-19.
# Columns are left endpoints (in thousandths) of the two initial
# root brackets, R times 1000 and the coefficients defining L.
PARAM=[
(183,152,1206,20,50,40,20),
(161,146,1099,20,62,120,40),
(158,143,1109,20,63,120,80),
(154,145,1065,20,65,170,300),
(151,144,1046,20,67,190,300),
(150,145,1037,20,68,180,340),
(151,147,1033,20,67,180,300),
(149,144,1034,20,69,180,340),
(148,141,1045,20,70,200,400),
(148,142,1039,20,70,180,440),
(147,141,1041,20,71,190,460),
(147,141,1041,20,70,200,440),
(147,140,1049,20,71,200,440),
(146,140,1047,20,71,200,480),
(148,142,1044,20,70,190,420),
(146,140,1046,20,71,200,480),
(146,139,1045,20,71,200,480),
(145,139,1049,20,72,200,520),
(145,138,1052,20,72,210,520),
(145,139,1049,20,72,200,520),
(144,138,1051,20,72,210,520),
(144,136,1055,100,364,1100,2600)
]
SPECIAL=[20,72,230,390]


def bound(data):
    n,k=data['n'],data['id']
    i={4:0,6:1,10:3}[n]+k-1
    a0,b0,p,*C=PARAM[i]
    q=1000
    base=table(list(map(tuple,data['base'])))[0]
    key=({15:"003003",17:"000340"}.get(k,data['w']) if n==10 else data['w'])
    cover=data['rows'][key]
    A=isolate(base,a0,a0+1)
    B=isolate(cover,b0,b0+1)
    no_smaller_root(base,A)
    no_smaller_root(cover,B)
    require(1032*B[1]<1000*A[0] and q*A[1]<p*B[0],"comparison factor")
    d=n//2
    for j in range(d+1):
        prove(base,A,j,1,j==d,5*d,C)
    D=[x*p**j*q**(3-j) for j,x in enumerate(C)]
    extra=[x*p**j*q**(3-j) for j,x in enumerate(SPECIAL)]
    if (n,k)==(10,1):require(all(x>=y for x,y in zip(extra,D)),"smaller auxiliary cut")
    switching=n==10 and k in (1,15,17)
    scope=data['rows'] if switching else {key:cover}
    alt=0
    for code,row in scope.items():
        try:
            prove(row,B,3*d,-1,code==key,15*d,D)
        except ArithmeticError:
            if (n,k)!=(10,1) or code==key:raise
            alt+=1
            smaller=(24*B[0]//25,24*B[1]//25+1)
            prove(row,smaller,3*d,-1,False,15*d,extra)
    c=isqrt(10**40*B[0]//A[1])
    require(c*c*A[1]<10**40*B[0] and (c+1)**2*A[0]>10**40*B[1],"ratio bound")
    return [n,k,key,A[0],B[0],c,len(scope),alt]


if __name__=="__main__":
    import sys,gzip,json
    from pathlib import Path
    files=sorted(Path(sys.argv[1]).glob("rows_*.json.gz"))
    require(len(files)==22,"provide 22 regenerated data files")
    for f in files:print(*bound(json.loads(gzip.decompress(f.read_bytes()))),flush=True)
