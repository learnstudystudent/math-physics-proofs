"""Build a manageable instance of the planar cubic recipe.

This is a topology check only. The small graph is not asserted to exhibit
a prescribed optimization pattern. The certificate for ABAC is separate.
Run with Python >= 3.10 and NetworkX >= 3.
"""
import networkx as nx
from itertools import product
from collections import defaultdict

def checked(test,msg):
    if not test: raise ArithmeticError(msg)

def reservoir(L):
    # Every primal vertex is a small triangle on the surface. Sides are
    # unordered pairs of integer-coordinate corners in the triangulation.
    sides=defaultdict(list)
    for face,c,i,j in product(range(3),(0,L),range(L),range(L)):
        def pt(a,b):
            coord=[a,b]
            coord.insert(face,c)
            return tuple(coord)
        v,w,y,z=pt(i,j),pt(i+1,j),pt(i+1,j+1),pt(i,j+1)
        for k,tri in enumerate(((v,w,y),(y,z,v))):
            tid=('T',face,c,i,j,k)
            for r in range(3):
                sides[tuple(sorted([tri[r-1],tri[r]]))].append(tid)
    g=nx.Graph()
    for p in sides.values():
        checked(len(p)==2 and p[0]!=p[1],'surface')
        g.add_edge(*p)
    checked(len(g)==12*L*L and g.size()==18*L*L,'dual order')
    x,y=next(iter(g.edges()))
    g.remove_edge(x,y)
    g.add_edges_from([(x,'r'),('r',y)])
    ok,emb=nx.check_planarity(g)
    checked(ok,'reservoir nonplanar')
    seen=set()
    walks=[]
    for x,y in emb.edges():
        if (x,y) not in seen:
            face=emb.traverse_face(x,y,seen)
            walks.append(len(face))
    checked(max(walks)<=9 and len(walks)==6*L**2+2,'dual degrees')
    return g

def base(L,orders,n):
    q=len(orders)
    checked(q>=2 and q&(q-1)==0 and n>=2,'parameters')
    g=reservoir(L)
    g.add_edges_from([('r',1)]+[(i//2,i) for i in range(2,2*q)])
    num=2*q
    def fresh():
        nonlocal num
        num+=1
        return num
    def capped():
        t,r,a,b,c,d=[fresh() for _ in range(6)]
        g.add_edges_from(((t,r),(r,a),(r,b),(a,c),(a,d),(b,c),(b,d),(c,d)))
        return t
    twist=[]
    for i,order in enumerate(orders):
        prev=i+q
        for k in order:
            checked(k>=2,'path length')
            u,v=fresh(),fresh()
            g.add_edge(prev,u)
            for _ in range(2):
                nx.add_path(g,[u]+[capped() for _ in range(k-1)]+[v])
            prev=v
        tail=[capped() for _ in range(n)]
        nx.add_path(g,[prev]+tail+[i+q])
        twist.append((tail[-1],i+q))
    size=12*L**2+1+2*q-1+sum(6*n+sum(12*k-10 for k in word) for word in orders)
    checked(len(g)==size and 2*g.size()==3*size,'size formula')
    checked(nx.is_connected(g) and nx.check_planarity(g)[0],'planar connected base')
    checked(not nx.number_of_selfloops(g) and all(k==3 for v,k in g.degree),'simple cubic')
    return g,twist

def cover(g,d,xy):
    h=nx.Graph()
    for a,b in g.edges:
        offset=int((a,b)==xy)-int((b,a)==xy)
        for i in range(d):
            h.add_edge((a,i),(b,(i+offset)%d))
    checked(nx.is_connected(h) and len(h)==d*len(g),'connected lift')
    for (a,i) in h.nodes:
        checked(h.degree[a,i]==3 and {v for v,j in h[a,i]}==set(g[a]),'local bijection')
    return h

if __name__=='__main__':
    for L,n,orders in [(3,2,[[],[]]),(4,3,[[2],[3],[],[2,2]]),
                       (6,8,[[3,5,4],[2,3],[3,3,3],[5]])]:
        g,twists=base(L,orders,n)
        for d in (2,3,4,5,8):
            for edge in twists:cover(g,d,edge)
        print('PASS  L =',L,'base vertices =',len(g),'edges =',g.size(),
              'connected lifts tested =',5*len(twists))
