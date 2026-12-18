"""Sharp first Lee-Yang zero inequalities for the five connected 8-vertex
simple cubic bases and all their connected three-sheeted covers.
Only proven integer signs and root enclosures, no floating-point arithmetic.
"""
from math import isqrt
from pathlib import Path
import json
import argparse
import cubic_graphs as graph
from cube_bound import P, isolate, no_smaller_root, prove
from check_constants import require

# matching root lower brackets on grid of thousandths, extremal wiring
# (indices in the lexicographically ordered S_3), common numerator for d,
# R, and orbit counts. These are candidates; all are checked at run time.
INPUT=[
    (156,149,'00330',[5,16,40,50],21,20,165),
    (152,144,'00330',[3,10,27,30],53,50,446),
    (151,142,'00033',[5,17,50,50],16,15,167),
    (150,139,'00003',[5,17,50,50],27,25,73),
    (150,139,'00030',[5,17,50,50],27,25,148),
]


def ratio(x,y,j=20):
    lo=10**j*x[0]//y[1]
    require(lo*y[1]<10**j*x[0] and 10**j*x[1]<(lo+1)*y[0],"ratio interval")
    return lo


def print_decimal(x,j=20):
    return f"{x//10**j}.{x%10**j:0{j}d}"


def test(record=None):
    counts=0
    bounds=0
    extrema=[]
    ledger=[]
    require(len(graph.generate())==552,"base enumeration")
    print("Connected simple cubic graphs (degree-three star fixed): 552.")
    for g in graph.bases():
        l,r,word,C,p,q,n=INPUT[g.key-1]
        require(C[0]>0 and min(C)>0 and p>q>0,"positive coefficients and ratio")
        cl=g.classes()
        require(len(cl)==n and sum(cl.values())==7682,"bad classification")
        w=tuple(map(int,word))
        require(w in cl,"missing witness")
        a=graph.table(g.edges())[0]
        b=graph.table(g.edges(w))[0]
        A=isolate(a,l,l+1)
        B=isolate(b,r,r+1)
        no_smaller_root(a,A)
        no_smaller_root(b,B)
        require(B[1]<A[0] and q*A[1]<p*B[0],"R too small")
        require(1047*B[1]<1000*A[0],"common anisotropy")
        scaled=isqrt(10**40*B[0]//A[1])
        require(scaled**2*A[1]<10**40*B[0] and 10**40*B[1]<(scaled+1)**2*A[0],"square root")
        extrema.append(scaled)
        print("G",g.key,"aut",len(g.autos),"coverage",sum(cl.values()),"classes",len(cl),"w",word,"size",cl[w])
        print("  edges",''.join(str(i)+str(j)+' ' for i,j in g.E).strip())
        print("  tree",g.tree,"free",g.free)
        print("  d coefficients",C,"R",p,q)
        print("  a b lower numerators (denominator 10^36)",A[0],B[0])
        print("  a/b and sqrt(b/a) truncated to 20 places",print_decimal(ratio(A,B)),print_decimal(scaled))
        print("  matching base",[(-1)**j*x[0] for j,x in enumerate(a)])
        print("  matching lift",[(-1)**j*x[0] for j,x in enumerate(b)])
        D=[x*p**j*q**(3-j) for j,x in enumerate(C)]
        for i in range(5):
            bounds+=prove(a,A,i,1,i==4,20,C)
        cover=[]
        for code,mult in cl.items():
            f,peak=graph.table(g.edges(code))
            bounds+=prove(f,B,12,-1,code==w,60,D)
            cover.append([code,mult,f])
            counts+=1
        ledger.append({'id':g.key,'edges':g.E,'tree':g.tree,'free':g.free,'base':a,'covers':cover})
        print("  PASS",g.key,flush=True)
    require(counts==999 and bounds==61454 and len(ledger)==5,"total positive inequalities")
    require(extrema[0]>max(extrema[1:])+1,"largest constant")
    if record:
        data=(json.dumps(ledger,separators=(',',':'))+'\n').encode("ascii")
        Path(record).write_bytes(data)
    print("PASS: five bases,",counts,"cover classes,",bounds,"positive coefficient bounds, 10 isolated roots.")
    print("Worst sharp constant is attained as a limit on G1.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger",help="save all regenerated subgraph polynomials as compact JSON")
    test(parser.parse_args().ledger)
