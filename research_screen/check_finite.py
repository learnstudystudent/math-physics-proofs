"""Exhaustive finite bridge using the published tail bound b >= 128*c*c.

Each row is checked independently. No guess of a threshold or persistence
is used. If the public bound is not taken as input, these tests certify only
the indicated finite intervals. Uses only the Python standard library.
"""
from concurrent.futures import ProcessPoolExecutor
from argparse import ArgumentParser
from check_rows import check_row, top_ratio, require


def inspect(block):
    c,lo,hi=block
    prev=None
    runs=[]
    trivial=0
    exact=0
    for b in range(lo,hi+1):
        p,q=top_ratio(c,b)
        if p<q:
            ok=False
            trivial+=1
        else:
            neg,zeros,k,fb=check_row(c,b,96)
            exact+=len(fb)
            ok=not neg
        if prev is None or prev!=ok:
            runs.append((b,ok))
        prev=ok
    return c,lo,hi,runs,trivial,exact


def verify(max_c,workers):
    require(workers>=1 and max_c>=1,"positive bounds")
    blocks=[]
    for c in range(1,max_c+1):
        stop=128*c*c
        for j in range(1,stop+1,150):
            blocks.append((c,j,min(j+149,stop)))
    coverage={}
    print("c first_success last_failure last_tested rows_with_negative_top fraction_fallbacks")
    count=0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for c,lo,hi,changes,top,amb in pool.map(inspect,blocks):
            last,events,trivial,extra=coverage.get(c,(0,[],0,0))
            require(lo==last+1 and lo<=hi,"gap or overlap")
            for start,flag in changes:
                if not events or flag!=events[-1][-1]:
                    events.append((start,flag))
            coverage[c]=(hi,events,trivial+top,extra+amb)
            count+=hi-lo+1
            if hi==128*c*c:
                require(len(events)==2 and events[0]==(1,False) and events[1][1],(c,events))
                t=events[1][0]
                print(c,t,t-1,hi,trivial+top,extra+amb,flush=True)
    require(count==128*sum(c*c for c in range(1,max_c+1)),"total coverage")
    print("PASS:",count,"rows. For each c the observed successes form a nonempty final segment.")
    print("For all later rows use the 128*c^2 theorem in the cited public supplement.")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--max-c",type=int,default=12)
    parser.add_argument("--workers",type=int,default=4)
    args=parser.parse_args()
    verify(args.max_c,args.workers)
