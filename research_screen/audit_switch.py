"""Second proof of the fixed-base reversal, using spin-cut counts.

Enumerate all 6^7 inputs. Verify the partition by explicit permutations of
the fibres using adjacency and graph connectivity instead of group tables.
No classification or numerical data file is used.
"""
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations,product
from math import comb
from collections import Counter
from argparse import ArgumentParser
from audit_cubic import spin,connected
from check_constants import require

T=[(0,2),(0,7),(0,8),(2,11),(7,6),(8,1),(1,4),(4,5),(4,10),(11,3),(3,9)]
F=[(1,11),(2,7),(3,10),(5,6),(5,9),(6,8),(9,10)]
S=list(permutations(range(3)))
R=(10,1,3,2,8,6,5,9,4,7,0,11)


def normalized(x,y): return (min(x,y),max(x,y))


def graph(k):
    return sorted([normalized(3*i+a,3*j+a) for i,j in T for a in range(3)]+
                  [(3*i+a,3*j+S[g][a]) for (i,j),g in zip(F,k) for a in range(3)])


def images(e):
    adj={}
    for i,j in e:
        adj[i,j//3]=j
        adj[j,i//3]=i
    for perm in (list(range(12)),R):
        for lab in S:
            v=[0]*36
            for i in range(3):v[i]=3*perm[0]+lab[i]
            for a,b in T:
                for i in range(3):v[3*b+i]=adj[v[3*a+i],perm[b]]
            inv={w:i for i,w in enumerate(v)}
            require(len(inv)==36,"permutation")
            q=tuple(S.index(tuple(inv[adj[v[3*a+j],perm[b]]]%3 for j in range(3))) for a,b in F)
            require(sorted(normalized(v[x],v[y]) for x,y in graph(q))==e,"wiring isomorphism")
            yield q


def single(edge):
    es=sorted([normalized(3*i+t,3*j+(t+(normalized(i,j)==edge))%3) for i,j in T+F for t in range(3)])
    return min(images(es))


def orbit_list():
    todo={q for q in product(range(6),repeat=7) if connected(36,graph(q))}
    require(len(todo)==279554,"connectivity enumeration")
    for k in sorted(todo):
        if k not in todo:continue
        found=set(images(graph(k)))
        require(k in found and found<=todo,"overlap")
        todo-=found
        yield k
    require(not todo,"coverage")


def signs(key):
    f,peak=spin(36,graph(key))
    result=""
    for num,den,upper,bottom in [(1,20,11473,100000),(2,5,153,10000),(93,100,445993,250000000)]:
        # Direct evaluation of (1+y)^18 P(u, x*y/(1+y)) from integer subgraph counts.
        a=[0]*19
        for j,v in enumerate(f):
            b=sum(h*num**i*den**(54-i) for i,h in enumerate(v))*(-upper)**j*bottom**(18-j)
            for k in range(j,19):a[k]+=comb(18-j,k-j)*b
        if a[-1]<0:result+="L"
        elif min(a)>0:result+="W"
        else:raise ArithmeticError(("ambiguous",key,num,den))
    return key,result


def main(workers):
    A=single((5,6))
    B=single((2,11))
    require(A!=B and B==single((3,11)),"witness identity")
    print("A",A,"B",B,flush=True)
    order=list(orbit_list())
    require(len(order)==23945 and A in order and B in order,"representatives")
    print("PASS: reachability and explicit fibre bijections, 279554 assignments and 23945 classes.",flush=True)
    counter=Counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for j,(key,r) in enumerate(pool.map(signs,order,chunksize=24),1):
            require(r==('LWL' if key==A else 'WLW' if key==B else 'LLL'),(key,r))
            counter[r]+=1
            if j%5000==0:print("verified",j,flush=True)
    print("PASS: independent spin certificates at all three couplings",sorted(counter.items()))


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=4)
    main(parser.parse_args().workers)
