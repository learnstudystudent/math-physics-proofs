"""Characterize the unique maximizing class by a single twisted edge.
Tests all 60 edge choices against the entire optimal class for each base.
Counts spanning trees both by enumeration and integer Laplacian cofactors.
"""
from itertools import combinations
from cubic_graphs import bases,reach,INV,M
from prove_cubic import INPUT
from check_constants import require


def count_by_minor(edges):
    # Bareiss elimination on a positive definite Laplacian minor.
    a=[[0]*7 for _ in range(7)]
    for i,j in edges:
        if i<7:a[i][i]+=1
        if j<7:a[j][j]+=1
        if i<7 and j<7:a[i][j]-=1;a[j][i]-=1
    last=1
    for k in range(6):
        pivot=a[k][k]
        require(pivot>0,"nonpositive principal minor")
        for i in range(k+1,7):
            for j in range(k+1,7):
                val=a[i][j]*pivot-a[i][k]*a[k][j]
                require(val%last==0,"Bareiss division")
                a[i][j]=val//last
        last=pivot
    return a[-1][-1]


def classify(g):
    pattern=tuple(map(int,INPUT[g.key-1][2]))
    canonical={key for key,q in g.images(pattern)}
    trees=[T for T in combinations(g.E,7) if reach(8,T)]
    require(count_by_minor(g.E)==len(trees),"matrix-tree comparison")
    score={e:sum(e in T for T in trees) for e in g.E}
    count=max(score.values())
    wanted={e for e in g.E if score[e]==count}
    reps=[]
    for E in g.E:
        require(len(trees)-score[E]==count_by_minor([t for t in g.E if t!=E]),"edge count")
        for cycle in (3,4):
            # Twist a single edge. Then normalize along the same spanning tree.
            u=[0]*8
            def wire(a,b):
                if (a,b)==E:return cycle
                if (b,a)==E:return INV[cycle]
                return 0
            for a,b in g.tree:u[b]=M[u[a]][wire(a,b)]
            k=tuple(M[M[u[a]][wire(a,b)]][INV[u[b]]] for a,b in g.free)
            require((k in canonical)==(E in wanted),"spanning tree criterion")
            if k==pattern:reps.append(E)
    require(reps,"missing representative")
    return trees,count,wanted,sorted(set(reps))


if __name__=="__main__":
    for G in bases():
        trees,count,wanted,reps=classify(G)
        print("G",G.key,"trees",len(trees),"max containing",count,"eligible",len(wanted),
              "example",reps[0],"eligible edges",sorted(wanted))
    print("PASS: 60 edges and both 3-cycles. Extremal if and only if the edge score is maximal.")
