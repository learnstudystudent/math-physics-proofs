"""Independent coefficient replay of fixed_coupling.py from the ledger.

Homogenize in u first, work with each graph individually, then combine
the two expressions after homogenization. The graph ledger is independently
verified by audit_cubic.py. No graph or polynomial operations are imported
from the verifier that generated the first comparison certificate.
"""
from math import comb
from pathlib import Path
from functools import lru_cache
import sys,json
from check_constants import require
from audit_cubic import DATA


@lru_cache(None)
def topower(c,k):
    f=[1]
    for _ in range(k):
        result=[0]*(len(f)+len(c)-1)
        for i,t in enumerate(f):
            for j,h in enumerate(c): result[i+j]+=t*h
        f=result
    return f


def field(rows,C,ratio,h):
    # Let u=z/(1+z). The homogeneous denominator for L(Ru) is
    # d(z) = sum_i C_i p^i q^(3-i) z^i(1+z)^(3-i).
    p,q=ratio
    d=tuple(sum(C[i]*comb(3-i,k-i)*p**i*q**(3-i) for i in range(k+1)) for k in range(4))
    parts=[]
    for j,row in enumerate(rows):
        k=60-3*(12-j)
        require(len(row)<=k+1,"degree bound")
        # This computes d(z)^(12-j) (1+z)^k p_j(z/(1+z)).
        r=[0]*(k+1)
        for m,v in enumerate(row):
            for s,t in enumerate(topower((1,1),k-m)):
                r[s+m]+=t*v
        f=[0]*61
        for i,v in enumerate(topower(d,12-j)):
            for k,t in enumerate(r):
                f[i+k]+=v*t
        parts.append([u*(-d[0]*h)**j*1000**(12-j) for u in f])
    # Horner-style multiplication, truncated to each existing row size.
    # Compute sum a_j(z) y^j (1+y)^(12-j) by a Pascal sweep.
    for level in range(12):
        for j in range(level,-1,-1):
            parts[j+1]=[x+y for x,y in zip(parts[j],parts[j+1])]
    return parts


def test(source):
    data=json.loads(Path(source).read_text(encoding="ascii"))
    count=good=zero=0
    for item,(w,a,b,C,ratio),h in zip(data,DATA,(150,145,143,140,140)):
        reps={tuple(k):f for k,n,f in item['covers']}
        W=field(reps.pop(tuple(map(int,w))),C,ratio,h)
        require(max(W[12])<0,"bad endpoint")
        for k,rows in reps.items():
            H=field(rows,C,ratio,h)
            for i in range(13):
                # Directly lengthen by multiplying by (1+z)^4 after subtraction.
                dif=[x-y for x,y in zip(W[i],H[i])]
                for _ in range(4):
                    dif=[u+v for u,v in zip([0]+dif,dif+[0])]
                res=[100*x+y for x,y in zip(dif,W[i]+[0]*4)]
                require(len(res)==65 and min(res)>=0 and (i>0 or res[0]>0),(k,i))
                good+=sum(v>0 for v in res)
                zero+=res.count(0)
            count+=1
        print("PASS: base",item['id'],"competitors",len(reps),flush=True)
    require((count,good,zero)==(994,813982,25948),"wrong totals")
    print("PASS: 994 competitors, 305 endpoint coefficients and 839930 comparison coefficients.")


if __name__=="__main__":
    test(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("cubic_ledger.json"))
