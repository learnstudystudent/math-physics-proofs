"""Strictly exclude every cover other than two candidates, for all 0<u<1.
This is the coefficient part of the switch-count theorem. Use --audit for
the independent vertex-spin route. All parameters are inputs to verify.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import zip_longest
from small_proof import homogeneous
from small_bases import Graph,word
from check_constants import require
from cubic_graphs import table
from audit_cubic import spin
import switch_graph as s
import switch_all
import audit_switch
import audit_small
from audit_small import dyadic,mul

# index, early candidate, late candidate, h, cubic C. 12 denotes Fig. 5.
# In the last case the first candidate denotes A and the second B.
PARAMS={
    1:('000330','001220',14469,(20,71,142,790)),
    15:('003003','000003',13912,(10,37,107,240)),
    17:('000340','000030',13912,(10,37,107,240)),
    12:('0003000','0030403',14000,(10,37,60,610))}


def instance(k,key):
    if k==12:
        return 36,s.edges(tuple(map(int,key)))
    return 30,graph10(k).edges(tuple(map(int,key)))


@lru_cache(maxsize=3)
def graph10(k):
    # Rebuild the automorphism group here, on the prescribed base.
    from small_bases import normalized_maps
    from pathlib import Path
    lines=Path(__file__).with_name("catalog.txt").read_text("utf-8-sig").splitlines()
    a,= [r for r in lines if r.startswith("10 %s "%k)]
    code=a.split()[2]
    E=tuple((int(code[i]),int(code[i+1])) for i in range(0,len(code),2))
    return Graph(k,E,[p for p,H in normalized_maps(10,E,True)])


@lru_cache(maxsize=8)
def anchor(k,audit=False):
    a,b,h,C=PARAMS[k]
    n,es=instance(k,b)
    if audit:
        if k==12:es=audit_switch.graph(tuple(map(int,b)))
        else:
            T,F=audit_small.tree(10,graph10(k).E)
            es=audit_small.edges(T,F,tuple(map(int,b)))
        g=spin(n,es)[0]
        W=dyadic(g,h,C)
    else:
        g=table(es)[0]
        W=homogeneous(g,h,C,5*(n//2))
    require(max(W[-1])<0,("anchor endpoint",k))
    return g,W


def compare(data):
    k,key,es,audit=data
    a,b,h,C=PARAMS[k]
    g,W=anchor(k,audit)
    require(key not in (a,b),"wrong challenger")
    d=18 if k==12 else 15
    mult=50 if k==17 and key=="000130" else 100
    if audit:
        f=spin(2*d,es)[0]
        X=dyadic(f,h,C)
        R=[mul([x-y for x,y in zip(t,q)],[1,4,6,4,1]) for t,q in zip(W,X)]
    else:
        f=table(es)[0]
        dif=[[x-y for x,y in zip_longest(t,q,fillvalue=0)] for t,q in zip(g,f)]
        R=homogeneous(dif,h,C,5*d+4)
    z=[mult*v+u for r,t in zip(R,W) for v,u in zip(r,t+[0]*4)]
    require(len(z)==(d+1)*(5*d+5) and z[0]>0,"coefficient layout")
    return k,key,z.count(0),len(z),min(z)>=0


def jobs(k,audit):
    a,b,h,C=PARAMS[k]
    if k==12:
        if audit:
            require((word(audit_switch.single(s.A)),word(audit_switch.single(s.B)))==(a,b),"candidate index")
            choices={word(code):audit_switch.graph(code) for code in audit_switch.orbit_list()}
        else:
            require((word(min(s.orbit(s.norm_edge(s.A)))),word(min(s.orbit(s.norm_edge(s.B)))))==(a,b),"candidate index")
            choices={word(code):s.edges(code) for code,m in switch_all.reps()}
    else:
        G=graph10(k)
        if audit:
            choices=dict(audit_small.rep_list(10,G.E,G.autos))
        else:
            choices={word(code):G.edges(code) for code in G.classes()}
    require(len(choices)=={1:556,15:580,17:580,12:23945}[k],"orbit count")
    require(a in choices and b in choices and a!=b,"the candidate pair")
    return [(k,code,E,audit) for code,E in choices.items() if code not in (a,b)]


def run(workers,audit,part):
    print("Route:","spin counts" if audit else "edge subsets",flush=True)
    sizes=[]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for k in part:
            print("Graph",k,flush=True)
            tasks=jobs(k,audit)
            bad=[];total=zero=0
            for j,(key,code,z,m,ok) in enumerate(pool.map(compare,tasks,chunksize=24),1):
                require(key==k,"job index")
                total+=m;zero+=z
                if not ok:
                    bad.append(code)
                    if len(bad)<8:print("inspect",k,code,flush=True)
                if j%4000==0:print("checked",j,"unresolved",len(bad),flush=True)
            require(not bad,("failed",len(bad),bad[:8]))
            sizes.append(len(tasks))
            print("PASS",k,len(tasks),"competitors",total-zero,"positive",zero,"zero",flush=True)
    print("PASS: all",sum(sizes),"strict exclusions for all positive couplings.")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--workers",type=int,default=4)
    ap.add_argument("--audit",action="store_true")
    ap.add_argument("--part",type=int,nargs="+",choices=list(PARAMS),default=list(PARAMS))
    opts=ap.parse_args()
    run(opts.workers,opts.audit,opts.part)
