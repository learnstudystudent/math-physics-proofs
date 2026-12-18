"""Independent, finite checks for the optimal-cover theorem.

Python 3.10+, standard library. The checks are not the infinite proof.
The size certificate treats gigantic exponents symbolically. No construction
of the graph with cube side 2**(10**195) is attempted. See optimal-covers.tex.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, combinations, product
from math import comb, factorial, prod
import json
from pathlib import Path


def require(test, why):
    if not test:
        raise ArithmeticError(str(why))


def add(a,b):
    v=[0]*max(len(a),len(b))
    for p in (a,b):
        for i,c in enumerate(p): v[i]+=c
    return v


def negative(a):
    return [-x for x in a]


def mul(a,b):
    s=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            s[i+j]+=v*w
    return s


def compose(a,b):
    out=[0]
    for c in a[::-1]:
        out=add([c],mul(out,b))
    while len(out)>1 and not out[-1]:
        out.pop()
    return out


def derivative(p):
    return [i*x for i,x in enumerate(p) if i]


def lower(p,l,r):
    """Bernstein convex hull after affine substitution."""
    b=compose(p,[l,r-l])
    n=len(b)-1
    return min(sum(F(b[i]*comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1))


def encode():
    N=10**12
    K=1024*N
    n=10**65
    v1,v2,v3=([-i,1] for i in (1,2,3))
    poly=[mul(mul(v1,v2),v3),mul(v1,v2),negative(v3),[1]]
    word=(0,1,0,2)
    windows=[]
    for i in range(1,4):
        l,r=i-F(1,16),i+F(1,16)
        a,b=word[i-1:i+1]
        p=add(poly[a],negative(poly[b]))
        require(compose(p,[l])[0]<0<compose(p,[r])[0],('signs',i))
        slope=4*lower(derivative(p),l,r)
        gaps=[lower(add(poly[j],negative(poly[k])),l,r) for k in (a,b) for j in set(range(4))-{a,b}]
        require(min(gaps)>F(1,4) and slope>1,('window',i,slope,gaps))
        windows.append([str(l/4),str(r/4),str(min(gaps)),str(slope)])
    for i in range(4):
        l=i+(F(1,16) if i else 0)
        r=i+1-(F(1,16) if i<3 else 0)
        for j,p in enumerate(poly):
            require(lower(negative(p) if j==word[i] else p,l,r)>=F(1,16**3),('off window',i,j))
    raw=[compose(p,[5-N,N]) for p in poly]
    z=[mul(p,[-1,2,-1]) for p in raw]
    z=[p+[0]*(6-len(p)) for p in z]
    shifts=[max(0,-min(x)) for x in zip(*z)]
    counts=[[a+b for a,b in zip(p,shifts)] for p in z]
    lens=[sum(c*(K+i) for i,c in enumerate(m)) for m in counts]
    require(len(set(lens))==len(set(map(sum,counts)))==1,'balanced')
    require(max(sum(map(abs,p)) for p in raw)<=(2*N)**3,'coefficient sizes')
    for row,original in zip(counts,raw):
        require(min(row)>=0 and sum(row)<10**39,'counts')
        signed=[c-s for c,s in zip(row,shifts)]
        require(sum(signed)==sum(i*c for i,c in enumerate(signed))==0,'moments')
        require(signed[:len(original)+2]==mul(original,[-1,2,-1]),'difference')
    size=sum(c*(12*(K+i)-10) for i,c in enumerate(counts[0]))
    require(size<10**56 and 7*size+100<10**58,'bounded walk')
    require((2*N)**3*10**6*N**2 < 2**(1024-500),'C1 encoding')
    require(F(4*(K+5)*2,N)<10000 and F(4*K*2,N)+8<=10000,'derivative')
    require(F(5,N)<F(factorial(3),30**3*9*10**6),'interval even at d=3')
    # 1/(2N) <= 1-u, so u^(2N) <= exp(-1) < 1/2.
    require(n+1-10**58>4*N and n>30*N,'walk and decay')
    require(7+4*(size+6*n)<F(100*n,3),'exterior size')
    # All d in the explicit example have rational c_d^2.
    for d,c2 in [(2,F(1,2)),(3,F(3,4))]:
        eta=1-F(1,2*d*d)
        gamma=(eta+c2)/2
        p=F(1,10000)
        require((1+p)**(-4*d)>gamma and eta/(1+p)**d>gamma,('exclusion',d))
        require(4*gamma-4*c2>=F(7,18),'limit separation')
        require(4*gamma-4*c2/(1-p)**2>F(1,10),'separation')
        require((1-F(5,N))**(6*d-1)>eta,'cap path')
        require(1<4*c2*(1-F(5,N))**2<=3 and abs(2-4*c2)<=1,'cyclic coefficients')
        require(4*c2*(1-F(5,N))**2*(1-F(1,100)**2)/(1+F(1,100)+F(1,100)**2)**2>F(1,2),'inverse slope')
    # Substitute sqrt M >= 2^(n^3), a=2^(-100n), B>=2^(-K) N^(-2)
    # in the elementary estimates. Only exponents are operated on.
    bits=lambda x:x.bit_length()
    require(n**3>n**2+bits(10**12*n*n),'transfer')
    require(n**2//2>400*n+bits(10**8*n*n),'root conditioning')
    require(n**2//6>bits(10**8*(1+3600*n))+4,'inverse error')
    require(n**2//3>4*n+K+bits(10**20*n*N*N)+100,'score transfer')
    spec={'D':3,'H':2,'N':N,'K':K,'n':n,'L':'2^(n^3)','word':'ABAC',
          'X':'1-(5-4*tprime)/N','windows_and_lower_bounds':windows,
          'cells_per_ring':sum(counts[0]),'vertices_in_one_list':size,
          'exterior_vertices':7+4*(size+6*n),
          'vertices_full_base':'exterior_vertices + 12 L^2 + 1',
          'counts_by_k_from_K_to_K_plus_5':dict(zip('ABCD',counts))}
    print('PASS  ABAC. Cells/ring =',sum(counts[0]),'vertices/list =',size)
    print('PASS  Window bounds (left, right, gap, derivative) =',windows)
    return spec


def check_cap_rows():
    """Every ordered-pair contribution once. Relabel the mixed pair to 0,1."""
    checks=0
    for d in range(2,9):
        A={0,1}
        for f in permutations(range(d)):
            B={f[0],f[1]}
            arcs=set(enumerate(f))|set(product(A,B))
            row=Counter(i for x,y in arcs if x!=y for i in (x,y))
            if A&B:
                require(all(row[i]>=2 for i in A&B),('overlap',f))
            else:
                require(all(row[i]>=3 for i in A|B),('disjoint',f))
            checks+=1
    print('PASS  Defective-cap permutations through d=8:',checks)


def transitive(ps):
    V={0}
    while True:
        new=V|{p[i] for p in ps for i in V}
        if new==V: return len(V)==len(ps[0])
        V=new


def clean_counts():
    totals=[]
    for d,q in [(2,4),(3,4),(4,3),(5,2)]:
        tau=single=0
        for ps in product(permutations(range(d)),repeat=q):
            if not transitive(ps):continue
            tau+=1
            support=[[i for i,x in enumerate(p) if i!=x] for p in ps]
            degree=[2*sum(i in s for s in support) for i in range(d)]
            one=sum(bool(s) for s in support)==1
            require((max(degree)==2)==one and min(degree)>=2,('multigraph',ps))
            single+=one
        require(single==q*factorial(d-1),'cyclic count')
        totals.append((d,q,tau,single))
    print('PASS  Ordered clean tuples (degree, rings, transitive, cyclic) =',totals)


def cyclic():
    """Compare the whole field polynomial from raw spins with the trace recurrence."""
    tests=0
    for d in range(2,10):
        for num,den in ((1,5),(2,3),(17,19)):
            # b = B/A, P=num/den. Multiply T by den*A.
            B,A=3,5
            c0=[2]
            c1=[0,2*(den+num)*A]
            det=[4*num*den*B*B,0,4*num*den*A*A]
            a,b=c0,c1
            for _ in range(d-1):
                a,b=b,add(mul(c1,b),negative(mul(det,a)))
            coeff=[0]*(d+1)
            for s in product((-1,1),repeat=d):
                w=prod(den+num*s[i]*s[(i+1)%d] for i in range(d))
                # coefficient of x^(d-j), before multiplying by i^j
                raw=[1]
                for t in s:raw=mul(raw,[A,B*t])
                for j,v in enumerate(raw):coeff[d-j]+=w*v
            for j in range(d+1):
                jx=d-j
                if jx%2:require(coeff[j]==0,'odd moment')
                require(b[j]==(-1)**(jx//2)*coeff[j],('trace',d,j))
            tests+=1
    print('PASS  Whole-polynomial spin vs transfer comparisons:',tests)


def ring_walks():
    """Enumerate every tree-normalized two-sheet labeling of a ring with a cap, by cycle space.
    Dock, sites r,s and a subdivided K4 at r. s can be capped trivially.
    Test numerator lower bound by computing exact pair correlations via a high-T
    parity expansion on the full graph. Then compare with an independently
    enumerated isolated cap law. The marked sites are 0,1 on two sheets.
    """
    # A separate graph algorithm below tests all monodromies of the cap.
    d=2
    base=[(0,1),(1,2),(1,3),(3,4),(3,5),(4,6),(4,7),
          (2,0),(5,6),(5,7),(6,7)]
    require(len(set(base))==11,'base')
    def lift(labels):
        return [(2*x+i,2*y+(i^lab)) for (x,y),lab in zip(base,labels) for i in range(2)]
    def corr(edges,x,y):
        # Exact zero-field Ising integer weights for u=2/3, so 1+u ss' ~ 3+2ss'.
        # Calculate high-temperature parity components by eliminating a spanning forest.
        parent={i:i for i in range(16)}
        def find(i):
            while parent[i]!=i:i=parent[i]
            return i
        tree=[];chords=[]
        for i,j in edges:
            u,v=find(i),find(j)
            if u==v:chords.append((i,j))
            else:tree.append((i,j));parent[u]=v
        if find(x)!=find(y): return F(0)
        V=set(range(16));order=[]
        while tree:
            counts=Counter(v for e in tree for v in e)
            v=next(v for v in V if counts[v]==1)
            i,j=next(e for e in tree if v in e)
            tree.remove((i,j));order.append((v,i+j-v));V.remove(v)
        def total(mask):
            score=0
            for use in product((0,1),repeat=len(chords)):
                k=sum(use)
                h=mask
                for (i,j),on in zip(chords,use):
                    if on:h^=1<<i|1<<j
                for i,j in order:
                    if (h>>i)&1:
                        k+=1;h^=1<<i|1<<j
                if not h:score+=2**k*3**(len(edges)-k)
            return score
        return F(total(1<<x|1<<y),total(0))
    def direct_cap(edges):
        z=s=0
        for bits in range(1,1<<10,2):
            w=prod(1 if ((bits>>(i-6))^(bits>>(j-6)))&1 else 5 for i,j in edges)
            z+=w;s+=w*(-1 if bits&2==0 else 1)
        return F(s,z)*F(2,3)**2
    u=F(2,3);a,b=u,u*u
    for labels in product((0,1),repeat=4):
        edges=lift((0,)*7+labels)
        t=direct_cap([(i,j) for i,j in edges if i>=6 and j>=6])
        if any(labels[1:]):require(t>=u**11,'cap path check')
        observed=corr(edges,0,1)
        mixed=t if labels[0]==0 else 1
        lower_bound=((a*a+b*b)*t+2*a*b*mixed)/(1+a*b)**2
        exact=((a*a+b*b)*t+2*a*b*mixed)
        exact/=((1+a*b)**2 if labels[0]==0 else 1+(a*b)**2+2*a*b*t)
        require(observed==exact and observed>=lower_bound,('cap law',labels))
    print('PASS  All 16 two-sheet labelings on the reduced ring, including all cap twists.')


def test_bounds():
    # The inequalities below are monotone for D>=d; take D=d at the worst case.
    for d in range(2,301):
        h=F(1,10**6*d**3)
        require(6*d*h<F(1,2*d*d),'short paths')
        require(F(17,13)**3*9*d*h<F(1,2),'tail ratio')
        eps=10**6*d*d*h*h
        require(2*(1-9*d*h-eps)>F(3,2),'twisted case')
        require((5*eps+2*h)/(1-2*eps-h)<F(1,10**5),'phase')
        e=F(factorial(d),(10*d)**d)
        require(e*d<1 and 2*(2*d*e*e*F(1,10**6*d*d)+e/20)<e/3,'independent proof')
    require(4*13**3*9**2<10**6,'geometric constant')
    print('PASS  Numerical inequalities for degrees 2..300 (supplement to the analytic bounds).')


def main():
    spec=encode()
    spec_path=Path(__file__).with_name('ABAC.json')
    if spec_path.exists():
        require(spec==json.loads(spec_path.read_text(encoding='utf-8')),'ABAC.json')
    check_cap_rows();clean_counts();cyclic();ring_walks();test_bounds()
    print('PASS  All finite checks. General statements use the written proof.')


if __name__=='__main__':main()
