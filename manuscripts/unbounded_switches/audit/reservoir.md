# A uniform trivalent reservoir and the first-root comparison

This note proves the reservoir estimate with absolute constants. The argument uses finite graphs only. Every vertex, including the attachment vertex and the added central vertex, carries the same imaginary field $it$. All edges have the same dimensionless coupling $\beta>0$, and $u=\tanh\beta$. Throughout this note assume
$$
1-10^{-7}\le u<1 .
$$
The crude constant is chosen for simple estimates. A finite set of prescribed couplings in this interval can use the same reservoir.

## 1. Construction and the geometric bound

For an integer $L\ge 3$, triangulate the surface of the Euclidean cube $[0,L]^3$ by unit squares divided along one diagonal apiece. Any choice of diagonals works. Every triangle has three different neighboring triangles. Two distinct triangles share at most one edge. The sphere dual of this triangulation is therefore simple and cubic. Subdivide one dual edge once, denoting its new degree-two vertex by $r$, and call the resulting graph $R_L$. The other vertices have degree three. Write
$$
M=|V(R_L)|=12L^2+1 .
$$
Joining $r$ to a central vertex $z$ by a bridge makes the port trivalent. The other two incidences of $z$ are reserved for the two arms of the construction.

The sphere dual $D_L$ of $R_L$ is the original triangulation with one duplicated edge. Every grid vertex on the cube surface has at most four incident grid edges and at most four incident square diagonals. At a corner the corresponding bounds are three and three. Consequently the maximum degree of $D_L$, counted with multiplicity, is at most nine. All faces of $R_L$ have boundary length at most nine. There are no loops in $D_L$. A simple cycle of length two using the two parallel edges is allowed.

For geometric details, embed the original sphere dual using triangle centroids joined through common edge midpoints and take $r$ at the chosen midpoint. Replace the corresponding original triangulation edge by two nearby arcs in its two incident triangles, respectively. Each arc crosses exactly the associated half of the subdivided dual edge once and crosses no other edge of $R_L$. The arcs can be taken in arbitrarily thin strips next to the original edge away from the endpoints, then joined to the endpoints inside the two triangles. All vertices of $D_L$ have integer coordinates and the coordinate span of each embedded edge is at most two in every coordinate.

**Geometric counting claim.** Fix two distinct vertices $v,w$ of $R_L$. For every $\ell\ge 2$ there are at most
$$
2(4\ell+5)^3 9^\ell
$$
simple dual cycles of length $\ell$ separating them.

Indeed, each such cycle lies in a closed axis-parallel box of coordinate spans at most $2\ell$. Enlarge its bounding box by one unit on each side. If $L\le 2\ell+2$, all cycle vertices are within sup distance $2\ell+2$ of either prescribed point. Otherwise the enlarged box has coordinate spans strictly less than $L$. In each coordinate direction at least one of the two opposite cube faces is disjoint from the box. The three resulting faces are connected through their common corner. Every point on the cube surface outside the enlarged box can be connected to one of these faces by a path on the surface avoiding the box. In fact, keep one coordinate that witnesses being outside the box and one boundary coordinate fixed, and move a remaining coordinate to its chosen face. If the two fixed coordinates coincide there is still a free coordinate. Thus the complement of the enlarged box on the surface is connected. The two points cannot both be outside it. Every vertex of the cycle is therefore within sup distance $2\ell+2$ of $v$ or $w$. An interval of length $4\ell+4$ contains at most $4\ell+5$ integers. Choosing a starting vertex and counting walks with at most nine choices per step proves the claim.

In independent bond percolation of parameter $p\ge u^3$ on $R_L$,
$$
\Pr(v\not\leftrightarrow w)
\le 2\sum_{\ell\ge2}(4\ell+5)^3[9(1-p)]^\ell <10^{-6}=:\epsilon .
\tag{1}
$$
To see the first inequality, the edge boundary of the open component of $v$ consists of closed edges. Its dual subgraph has even degree at every dual vertex, since every facial boundary walk changes sides of the cut an even number of times. Decompose the subgraph into edge-disjoint simple cycles, allowing parallel-edge digons. Every primal path from $v$ to $w$ crosses the cut an odd number of times, so at least one cycle separates them by the Jordan curve theorem. For the numerical bound, $9(1-p)\le 27\cdot10^{-7}=2.7\cdot10^{-6}$, and successive terms starting at $\ell=2$ have ratio at most $(17/13)^3(2.7\cdot10^{-6})<10^{-5}$. The initial term is less than $3.3\cdot 10^{-8}$. All estimates are independent of $L$.

## 2. Finite zero-field cluster identities

For any finite graph, put $p_0=1-e^{-2\beta}$. Expand each Boltzmann factor as
$$
e^{\beta\sigma_x\sigma_y}
=e^\beta\left((1-p_0)+p_0{\bf 1}_{\{\sigma_x=\sigma_y\}}\right).
$$
Summing over spins at zero field gives a probability on bond sets $\omega$ with weights proportional to
$$
p_0^{|\omega|}(1-p_0)^{|E|-|\omega|}2^{k(\omega)},
$$
where $k(\omega)$ counts components including isolated vertices. Given $\omega$, assign each component an independent uniform sign. This gives the zero-field spin law, in particular
$$
\langle\sigma_x\sigma_y\rangle=\Pr(x\leftrightarrow y),\qquad
\frac{Z(t)}{Z(0)}=\mathbb E_\omega\prod_K\cos(t|K|).
\tag{2}
$$
Here $K$ denotes an open component. Conditional on all other bonds, the probability of opening one bond is $p_0$ if its endpoints are already connected and $p_0/(2-p_0)=u$ otherwise. Every conditional probability given only earlier revealed bonds is consequently at least $u$. Exposing bonds with independent uniform random numbers couples this law above independent $u$-percolation. These identities hold for the finite graph even if it has bridges. The cluster law is always taken at zero field.

## 3. A twisted reservoir forces an early zero

Take any three-sheeted cover of the full base. Its restriction to $R_L$ is called trivial when it is three separate copies, up to fiber relabeling. If the restriction is nontrivial, some facial boundary of $R_L$ has nonidentity monodromy in $S_3$. One elementary proof gauges a primal spanning tree to the identity. Dual edges corresponding to the other primal edges form a spanning tree of faces. Indeed Euler's formula gives the correct count, and a cycle within this dual subgraph would disconnect the primal spanning tree, since a simple dual cycle has primal vertices on both sides. If all faces had identity holonomy, peeling leaves of the dual tree forces the remaining edge labels to be identities as well. This is a contradiction. Subdivision causes no problem since the same argument allows a digon in the dual.

Project the dominated independent $u$-bonds of (2) to $R_L$ by marking a base edge open only when all three of its lifts are open. These projected bonds are independent with probability $p=u^3$. Fix a nontrivial facial walk and one vertex $v$ on it. With probability at least
$$
1-9(1-u^3)-100\epsilon>0.999,
\tag{3}
$$
all edges of this walk are open and the projected component of $v$ has at least $0.99 M$ vertices. The case of the component follows from (1) by linearity of expectation and Markov's inequality applied to the number of vertices outside it. Independence between the two good events is unnecessary.

On this event a lift of the facial walk joins two different lifts of $v$. Lifting a path from $v$ to each vertex of its projected component then gives at least two distinct lifts of each vertex in a single open component $K$ of the full cover. Thus $|K|\ge1.98M$. This argument works for a transposition, a three-cycle, and a disconnected restriction of sheet counts $2+1$.

Fix the exterior graph before increasing $L$ and take $M$ large enough that the entire cover has at most $3.01M$ vertices. At $t_0=2\pi/(5M)$,
$$
0.792\pi\le |K|t_0\le 1.204\pi,
\qquad
\sum_{K'\ne K}|K'|t_0\le0.412\pi .
$$
The first cosine is at most $-0.75$ and the product of the other cosines is at least $\cos(0.412\pi)>0.25$, using $\cos x\cos y\ge\cos(x+y)$ for nonnegative angles with sum below $\pi/2$. The expectation in (2) is at most
$$
-0.999(0.75)(0.25)+0.001<0 .
$$
Since $Z(0)>0$ and $Z(t)$ is real and continuous, the first positive zero of every such cover is strictly less than $2\pi/(5M)$.

## 4. A trivial reservoir transfers zero-field order

Suppose the restriction to $R_L$ is trivial. After relabeling across the bridge, each lift of $z$ carries its own copy of $R_L$. On one isolated zero-field copy, put
$$
X=\frac{\sigma_r}M\sum_{v\in R_L}\sigma_v,\qquad -1\le X\le 1 .
$$
By (1) and (2), $\mathbb E|1-X|=1-M^{-1}\sum_v\langle\sigma_r\sigma_v\rangle\le\epsilon$. Write $h=Mt$. Summing one copy and its bridge at fixed central spin $s=\pm1$, including the central field and suppressing the constant $Z_{R_L}(0)\cosh\beta>0$, gives
$$
w_s(h)=e^{ish/M}\bigl(\mathbb E\cos(hX)+i s u\,\mathbb E\sin(hX)\bigr).
\tag{4}
$$
This identity follows by spin reversal and $\sigma_r\sin(h\sum_v\sigma_v/M)=\sin(hX)$.

Write $w_+(h)=\rho(h)e^{i\theta(h)}$, lifting the phase continuously from $\theta(0)=0$. We record bounds to avoid requiring a thermodynamic limit. For $0\le h\le2$ let
$$
g(h)=\mathbb E e^{ihX}+i(u-1)\mathbb E\sin(hX).
$$
Then $|g-e^{ih}|\le 2\epsilon+1-u$ and $|g'-ie^{ih}|\le 3\epsilon+1-u$, using $|e^{ix}-e^{iy}|\le|x-y|$ and $|X|\le1$. Hence $\rho=|g|>0.999$. Since $\theta'=1/M+\operatorname{Im}(g'/g)$,
$$
|\theta'-(1+1/M)|\le
\frac{5\epsilon+2(1-u)}{1-2\epsilon-(1-u)}<10^{-5}.
\tag{5}
$$
For $M\ge1000$ the phase is strictly increasing through $[0,\pi/2]$ before $h=2$, and $|\theta(h)-h|<0.003$ for $0\le h\le2$.

Delete the reservoir copies and their bridges and call the remaining exterior cover $Y$, keeping the three vertices $z_1,z_2,z_3$. Its zero-field law is the ordinary Ising law. Let $N=|V(Y)|$, and set
$$
 C_Y=\sum_{i<j}\langle\sigma_{z_i}\sigma_{z_j}\rangle_Y .
$$
For a connected full cover with trivial reservoir, $Y$ is connected, so $0<C_Y\le3$ by (2) and positive couplings. Dividing the partition function by positive constants and $\rho(h)^3$ gives
$$
\mathbb E_Y
 \exp\left(i\theta(h)\sum_{j=1}^{3}\sigma_{z_j}
    +\frac{ih}{M}\sum_{v\in Y\setminus\{z_1,z_2,z_3\}}\sigma_v\right).
\tag{6}
$$
For $0\le h\le2$ this real function differs in absolute value by at most $2N/M$ from
$$
 f_Y(\theta)=\cos^3\theta-C_Y\sin^2\theta\cos\theta .
\tag{7}
$$
This comparison uses no derivatives of the exterior transfer. The odd spin moments in (7) vanish by zero-field symmetry. Its first positive zero is simple and equals
$$
\theta_Y^*=\arctan(C_Y^{-1/2}).
$$
On $[0,\theta_Y^*)$ the expression is positive and on $(\theta_Y^*,\pi/2)$ negative.

The finite exterior graph and any finite set of couplings are fixed first. For each $Y$ choose sufficiently small intervals around $\theta_Y^*$ inside $(0,\pi/2)$, disjoint whenever the values of $C_Y$ are different at a given coupling. The minimum of (7) from zero to the left endpoint is positive, and the value at the right endpoint is strictly negative. There are finitely many such tests. Take $L$ so large that $2N/M$ is smaller than every resulting strict margin. Equations (5)–(7) confine the true first root of every trivial-reservoir cover to its respective phase interval for a **common** phase map at each coupling. Thus strict inequalities among the $C_Y$'s give the reversed strict inequalities among first root angles. No assertion of uniform separation over a continuum of couplings is needed.

If a candidate satisfies $C_Y\le1/20$, then $\theta_Y^*\ge\arctan\sqrt{20}>1.35$. Choose its interval with lower endpoint above $1.30$. As $\theta(2\pi/5)<2\pi/5+0.003<1.30$, this candidate beats every nontrivial-reservoir restriction by Section 3. In particular any strict unique minimizer of $C_Y$ with this bound gives a strict unique maximizer up to the chosen covering equivalence, provided the trivial reservoir extensions of its exterior representatives are equivalent. Relabeling the three identical copies and their bridges gives this extension automatically for fiberwise equivalences fixing the base.

## 5. Scope and order of choices

The finite comparisons must be strict at the chosen couplings before enlarging $L$. Even exponentially small positive margins are allowed because the reservoir can grow after the exterior is fixed. Its size is not bounded efficiently here. The argument never lets $\beta$ depend on $L$, and uses only simple cubic graphs after attachment. The entire exterior field, including the central field in (4), is uniform. No vertex without a field or edge with a different coupling is introduced.

## 6. Two-sheet version

The construction and estimates in Sections 1–2 are unchanged. For a nontrivial restriction of a two-sheeted cover, take the independent projected bonds with $p=u^2\ge u^3$. A nonidentity face swaps the two copies of $v$, so (3) still gives a component of size at least $1.98M$ with probability above $0.999$. For a fixed exterior the full graph has at most $2.01M$ vertices for large $M$. The estimates at $t_0=2\pi/(5M)$ remain valid because the bounds of Section 3 used only the weaker upper limit $3.01M$.

For the trivial restriction, (4)–(5) apply without any change, independently on both lifts of $z$. In (6) replace the sum of three spins by the sum of two, omit precisely those two spins in the second sum, and divide by $\rho(h)^2$. The approximation with uniform error at most $2N/M$ becomes
$$
 f_Y(\theta)=\cos^2\theta-C_Y\sin^2\theta,\qquad
 C_Y=\langle\sigma_{z_1}\sigma_{z_2}\rangle_Y\in(0,1].
$$
Again the first positive zero is simple, at $\arctan(C_Y^{-1/2})$, and gives the same strict comparison. The same $1/20$ threshold is sufficient to exclude all twisted reservoirs. Both degrees can use one common large $L$ by taking a maximum over all finitely many required margins.

## 7. Uniform comparison and transverse exchanges on a compact interval

The same construction supports a stronger statement. Fix a compact interval $I$ of finite positive couplings $\beta$ satisfying the stated lower bound on $u$. Fix the exterior and let $d\in\{2,3\}$. In the common coordinate $\theta$ of (4)–(5), the true first phases of all connected covers with trivial reservoirs converge in $C^1(I)$ to their respective $\theta_Y^*(\beta)$. In particular, a finite pattern of strict maxima separated by isolated two-way transverse crossings persists, with one crossing in each prescribed sufficiently small open neighborhood, for large $L$.

### 7.1. An energy variance bound

On the isolated reservoir write $E=\sum_{vw\in E(R_L)}\sigma_v\sigma_w$ and $x=e^{-2\beta}$. For an induced subgraph $H$ of $D_L$, let
$$
 Q(H;x)=\sum_{\substack{A\subseteq E(H)\\ \deg_A(v)\ {\rm even\ for\ all}\ v}} x^{|A|}.
$$
The disagreed edges of each spin configuration form an even subgraph in the dual, by parity on every face. Conversely any such even subgraph is obtained from exactly two spin configurations. For example, fix one spin and transport signs along primal paths, changing sign at each crossed dual edge of the subgraph. The parity condition makes this rule independent of the path because the facial boundaries span the cycle space on the sphere. This last fact also follows by summing modulo two the facial boundaries on one side of each simple primal cycle. Thus
$$
 Z_{R_L}(0)=2e^{\beta |E(R_L)|} Q(D_L;x),\qquad
 \operatorname{Var}_\beta(E)=4(x\partial_x)^2\log Q(D_L;x).
 \tag{8}
$$

For every $H$, every $v\in V(H)$, and complex $|x|\le 1/36$, one has $Q(H;x)\ne0$ and
$$
 \left|\frac{Q(H;x)}{Q(H-v;x)}-1\right|\le \frac12.
 \tag{9}
$$
Indeed the empty graph has polynomial one. Induct on the number of vertices. Decomposing an even edge set according to the component of $v$ gives
$$
 Q(H;x)=Q(H-v;x)+
 \sum_{\gamma} x^{|E(\gamma)|} Q(H-V(\gamma);x),
$$
where $\gamma$ runs over connected, nonempty even edge sets containing $v$ and their incident vertices. For $\ell=|E(\gamma)|$ we have $\ell\ge2$, $|V(\gamma)|\le\ell$, and at most $9^\ell$ choices. Each $\gamma$ has an Euler tour starting at $v$ and each step has at most nine choices, with parallel edges distinguished. Sequentially deleting the other vertices of $\gamma$ in $H-v$ and applying the induction hypothesis bounds
$$
 \left|\frac{Q(H-V(\gamma);x)}{Q(H-v;x)}\right|
 \le 2^{\ell-1}.
$$
The absolute deviation in (9) is at most
$\sum_{\ell\ge 2}(9|x|)^\ell 2^{\ell-1}\le 1/4$.
This proves the claim including nonvanishing.

Summing the principal logarithms of successive deletion ratios constructs the analytic branch of $\log Q(D_L;x)$ equal to zero at $x=0$. For $|w|\le1/2$, the absolute series for $\log(1+w)$ is at most $\log 2$. Hence this branch has modulus at most $|V(D_L)|\log2$ throughout the disk. Cauchy's coefficient estimates and (8) now give
$$
 \operatorname{Var}_\beta(E)
 \le 4 |V(D_L)|\log 2\sum_{k\ge1} k^2 (36x)^k=O(M).
 \tag{10}
$$
Here $x=(1-u)/(1+u)\le10^{-7}$ and $|V(D_L)|=6L^2+2$. The implied constant is absolute.

### 7.2. The common phase coordinate

Differentiate $g$ of Section 4 at fixed $h$, using its form as the expectation of $G=\cos(hX)+iu\sin(hX)$. One obtains
$$
 \partial_\beta g
 =\mathbb E\big[G(E-\mathbb E E)\big]
   +i(1-u^2)\mathbb E\sin(hX).
$$
Since $|G|\le1$, (10) and Cauchy–Schwarz give $|\partial_\beta g|=O(\sqrt M)$ uniformly. Thus $\partial_\beta\theta=\operatorname{Im}(\partial_\beta g/g)=O(\sqrt M)$ at fixed $h$. Let $h_L(\theta,\beta)$ be the inverse in the first variable of the common phase map from (5), for $0\le\theta\le\pi/2$. The uniform positive lower bound on $\partial_h\theta$ gives
$$
 0\le h_L\le 2,\qquad
 \partial_\theta h_L=O(1),\qquad
 \partial_\beta h_L=O(\sqrt M).
$$
Consequently $h_L/M\to0$ in $C^1([0,\pi/2]\times I)$, with the $\beta$ derivative taken at fixed phase.

Let $S=\sum_{j=1}^d\sigma_{z_j}$ and $T=\sum_{v\in V(Y)}\sigma_v-S$. The exact normalized expression in this coordinate is
$$
 F_{Y,L}(\theta,\beta)=
   \mathbb E_{Y,\beta}\exp(i\theta S+i(h_L/M)T).
$$
The exterior expectation is a fixed finite sum with smooth weights. It follows that
$$
 F_{Y,L}\ \longrightarrow\
 f_Y(\theta,\beta)=\cos^{d-2}\theta\,
       (\cos^2\theta-C_Y(\beta)\sin^2\theta)
 \quad\text{in } C^1([0,\pi/2]\times I).
 \tag{11}
$$
This step uses the same phase map for every exterior. It does not require convergence of the maps $\theta(h,\beta)$ themselves.

### 7.3. Stability of the first root and the identity of the winner

For the finitely many connected exteriors, $C_Y$ is positive and continuous on $I$, so has a common positive lower bound once the exteriors are fixed. The limiting first roots lie uniformly inside $(0,\pi/2)$, with
$$
 \partial_\theta f_Y(\theta_Y^*,\beta)
 =-2\sqrt{C_Y(\beta)}\,\cos^{d-2}\theta_Y^*<0 .
$$
Compactness therefore supplies small tubes around the root graphs on which $\partial_\theta f_Y$ is uniformly negative. The function $f_Y$ has a positive minimum between phase zero and the lower tube boundary, and is strictly negative on the upper boundary. By (11) these properties persist for $F_{Y,L}$ for large $L$. Its first phase $\theta_{Y,L}$ then lies in the tube, is unique there, and converges uniformly to $\theta_Y^*$ by shrinking the tubes. The derivative formula
$$
 \frac{d\theta_{Y,L}}{d\beta}
 =-\frac{\partial_\beta F_{Y,L}}{\partial_\theta F_{Y,L}}
       (\theta_{Y,L},\beta)
$$
proves $C^1(I)$ convergence by (11).

Suppose that on $I$ the smallest $C_Y$ is always at most $1/20$. As in Section 4, the winning trivial-reservoir candidate therefore beats every twisted-reservoir cover uniformly for large $L$. After identifying equivalent covers, suppose further that the minimum is unique except at finitely many interior two-way ties where the difference of the two minimizing correlations has nonzero derivative. The map $C\mapsto\arctan(C^{-1/2})$ has strictly negative derivative for $C>0$. The limiting top phases thus have transverse two-way ties at the same parameters. Take disjoint closed neighborhoods of the ties with the intended pair uniformly above all competitors, their phase difference having derivative of fixed nonzero sign there, and opposite signs at the endpoints. On the remaining compact set the winning gap has a positive minimum. The proved convergence preserves all these strict inequalities for large $L$. Each neighborhood contains exactly one transverse top tie and there are no others. Since $t=h_L(\theta,\beta)/M$ is common and strictly increasing in phase, the first angles have the same order. At a tie their derivative difference equals that of the phases times the strictly positive factor $\partial_\theta h_L/M$, as the common partial derivative in $\beta$ cancels. The conclusion also holds with $u$ as parameter on any such compact interval by the smooth strictly monotone change of variables.
