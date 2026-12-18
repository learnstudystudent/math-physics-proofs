# Prescribed transverse changes of the optimal connected cover

## 1. Statement

All graphs in the conclusion are finite, simple and cubic. The base is planar. For a graph $G$, let
$$
 Z_G(t,\beta)=\sum_{\sigma\in\{-1,1\}^{V(G)}}
 \exp\left(\beta\sum_{vw\in E(G)}\sigma_v\sigma_w
           +it\sum_{v\in V(G)}\sigma_v\right).
$$
Here $\beta>0$ is the common coupling, $u=\tanh\beta$, and $t$ is the common field angle. Let $\tau_G(\beta)$ denote the smallest positive real zero in $t$. If the circle coordinate is $e^{2it}$, its first angle is $2\tau_G$, with the same ordering. A cover class means a connected $d$-sheeted cover of the specified base up to graph isomorphism commuting with the projection. We maximize $\tau$ over these classes.

**Theorem.** For every fixed integer $d\ge2$ there exists $u_d<1$ with the following property. Take any nondegenerate compact interval $I\subset(u_d,1)$ in the variable $u$, any finite word $j_0,\ldots,j_m$ of labels with adjacent labels different, and any $m$ ordered open windows in the interior of $I$ with disjoint closures. There is a connected planar simple cubic base with a distinct connected cover class $Y_j$ for each label. Along $I$, the unique maximizing class follows precisely this word, with one transverse exchange of the two indicated classes in each window. At an exchange precisely those two classes maximize. There are no other ties for the maximum on $I$. Windows may be arbitrarily small. Labels may recur. The corresponding assertion on compact intervals of finite $\beta$ follows by changing variables.

**Simultaneous form.** For any integer $D\ge2$, put
$$
 e_D=\frac{D!}{(10D)^D},\qquad u_D=1-\frac{10^{-6} e_D}{D^2}.
$$
The same base realizes the specified word and windows for every degree $d=2,\ldots,D$ simultaneously when $I\subset(u_D,1)$. The actual tie locations within the windows may depend on the degree. In the single-degree statement one may take $D=d$.

The single-degree threshold depends only on $d$. The number and positions of the windows, the labels and the interval are chosen after this threshold. All constructions are existential and no efficient size bound is asserted. The base need not be bridgeless. The statement concerns changes of the optimum and places no restriction on crossings between losing classes.

The argument below includes the finite reservoir estimates for arbitrary fixed $d$. Further geometric details and an alternative finite-angle comparison for two and three sheets appear in [reservoir.md](reservoir.md).

**Relation to prior work.** In [Yusuke Watanabe, *A Covering Conjecture for the First Lee–Yang Zero of the Ferromagnetic Ising Model*, arXiv:2612.02542v1](https://arxiv.org/abs/2612.02542v1), the principal comparison is between a cover and the base, allowing the disconnected trivial cover. Here the comparison is among connected covers of a prescribed degree. [Lemmas 2.2 and 2.13](https://arxiv.org/html/2612.02542v1#S2.Thmtheorem13) give the boundary form and first-zero simplicity. [Lemmas 11.12 and 11.13](https://arxiv.org/html/2612.02542v1#S11.Thmtheorem12) give the restoration polynomial and a weighted-forest bound. At zero background field the restoration polynomial reduces to the one below, and choosing a star centered at a marked vertex in that bound gives (1). We include direct proofs of the needed special cases for clarity. Our construction addresses the identity of the optimizing connected cover as the coupling varies. It does not resolve the comparison with the base in general.

## 2. A central polynomial and a row bound

For a finite ferromagnetic zero-field Ising graph with distinct marked vertices $z_1,\ldots,z_d$, define
$$
 p(x_1,\ldots,x_d)=
 \mathbb E\prod_{a=1}^d(x_a+i\sigma_{z_a}),\qquad
 p(x)=p(x,\ldots,x),\qquad
 c_{ab}=\mathbb E\sigma_{z_a}\sigma_{z_b}.
$$
Only even spin moments survive, so all coefficients are real. Write $R$ for the largest real zero of the diagonal polynomial.

### 2.1. Zero-free half-planes

For completeness, stability follows directly from the following finite form of the Lee–Yang argument. The generating polynomial in activities $w_v$ for negative spins has no zero when all $|w_v|<1$. In fact, give each edge its own endpoint variables and take the product of the factors
$$
 1+x(z+w)+zw,\qquad x=e^{-2\beta}\in(0,1).
$$
An edge factor is nonzero for $|z|,|w|<1$ since
$|1+xz|^2-|x+z|^2=(1-x^2)(1-|z|^2)>0$.
Contract pairs of variables belonging to the same vertex by replacing
$A+Bz+Cw+Dzw$ with $A+D\zeta$. For any fixed values of all other variables in the open unit disk, $A\ne0$ and $|D|\le |A|$, by applying the product-of-roots formula to $A+(B+C)t+Dt^2$ if $D\ne0$. Hence contraction preserves nonvanishing. Repeated contraction retains exactly the configurations with consistent spins at each vertex and their weights divided by $e^{\beta|E|}$. An isolated vertex contributes $1+w_v$. A spin reversal gives the analogous assertion when all $|w_v|>1$. This proves in particular that all zeros of $Z_G(t,\beta)$ in complex $t$ are real.

We need the strict boundary version for connected graphs. If all $|w_v|\le1$ and some $|w_v|<1$, the activity polynomial is nonzero. Prove this by induction on the number of vertices, with the one-vertex case immediate. At a strictly interior vertex write the polynomial as $A+w_v D$. The open-disk case implies $|D|\le|A|$ even at the given other boundary values, by continuous approximation from inside the disk. Moreover $A$ is the activity polynomial on the graph minus $v$, with each neighbor's activity multiplied by $e^{-2\beta}<1$ for each edge to $v$. Every remaining component has such a neighbor. By the induction hypothesis the product over these components is nonzero. Thus $|w_v D|<|A|$, proving the assertion.

To obtain the central polynomial, specialize unmarked activities to one by taking a common limit from below, and at the marked vertices put $w_a=(x_a-i)/(x_a+i)$, multiplying by $\prod_a(x_a+i)$ and a positive normalization. The result is nonzero whenever all $\operatorname{Im} x_a>0$, by Hurwitz's theorem and the leading coefficient one. One can apply the univariate theorem on a complex line through a proposed zero in direction $(1,\ldots,1)$ in a small disk, since that restriction is a nonzero monic polynomial. In particular the diagonal polynomial has only real roots. Spin reversal gives $p(-x)=(-1)^d p(x)$.

### 2.2. Exact row bound

For every marked vertex,
$$
                     R^2\ \ge\ \sum_{b\ne a}c_{ab}.                  \tag{1}
$$
To prove this, write $p_{-a}$ for the diagonal polynomial omitting vertex $z_a$, with the same spin law. For $\operatorname{Im} z>0$, this polynomial is nonzero by the preceding argument. The affine polynomial in the remaining variable $w$ equals
$$
 p(z)+(w-z)p_{-a}(z).
$$
Its zero cannot be in the open upper half-plane. Therefore $\operatorname{Im}(p(z)/p_{-a}(z))\ge\operatorname{Im} z>0$. Its reciprocal $B(z)=p_{-a}(z)/p(z)$ has negative imaginary part there. Cancel any common factors before considering the poles. All poles are real and simple, with positive residues. Indeed, near a pole of order $k$ the leading term is $b r^{-k}e^{-ik\phi}$ at $z=t+r e^{i\phi}$, with $b$ real and nonzero. For $k\ge2$ its imaginary part takes both signs for $0<\phi<\pi$. For $k=1$ it has the required sign only for $b>0$.

The expansion at infinity and partial fractions give
$$
 \sum_\nu\frac{w_\nu}{z-t_\nu}
   =B(z)=\frac1z+\frac{\sum_{b\ne a}c_{ab}}{z^3}+O(z^{-5}),
 \qquad w_\nu>0 .
$$
Indeed the coefficient of $z^{d-2}$ in $p$ is $-\sum_{i<j}c_{ij}$, and the analogous sum for $p_{-a}$ omits the pairs involving $a$. By parity, the absolute values of all roots of $p$ are at most $R$, so in particular $|t_\nu|\le R$. Comparing coefficients gives $\sum_\nu w_\nu=1$ and
$\sum_{b\ne a}c_{ab}=\sum_\nu w_\nu t_\nu^2\le R^2$.
This proves (1) including common and repeated roots.

In fact, for a connected graph all roots of $p$ are simple. At any real root $x$, replace just the $a$-th variable by $i$. The corresponding activity becomes zero, all other activities having modulus one. The strict boundary version proves that the resulting value $(i-x)p_{-a}(x)$ is nonzero. Hence the quotient $p_{-a}/p$ has no cancellations, and all its poles were proved simple. This argument also shows that $R$ varies smoothly with the coupling.

### 2.3. Positivity and edge deletion

Put $p_0=1-e^{-2\beta}$. Expanding
$$
 e^{\beta\sigma_v\sigma_w}
   =e^\beta\big(1-p_0+p_0{\bf 1}_{\sigma_v=\sigma_w}\big)
$$
and summing over spins gives a zero-field bond law proportional to
$p_0^{|\omega|}(1-p_0)^{|E|-|\omega|}2^{k(\omega)}$, where $k$ counts components including isolated vertices. Assigning independent uniform signs to its components recovers the spin law. A pair correlation equals the connection probability. More generally every even spin moment is the probability that each component contains an even number of marked occurrences, counting multiplicities. In particular all such moments are nonnegative. Every one-edge open probability conditional on all other bonds is at least $p_0/(2-p_0)=u$. The same is true conditioning on any subset of earlier reveals. Thus sequential sampling with common uniforms couples the bond law above independent $u$-percolation.

For clarity, the deletion comparison also follows from this representation. On the edge set of a fixed graph, update one uniformly chosen bond at a time using its conditional open probability. This is zero for deleted bonds and otherwise equals $u$ or $1-e^{-2\beta}$, depending on whether its endpoints are disconnected or connected by the remaining bonds. These probabilities are increasing in the other bonds and in the set of allowed edges. A common random update with a common uniform number therefore preserves ordered configurations. In each finite allowed system the chain is irreducible and aperiodic on allowed bond sets, with the specified bond law stationary. Starting from no open bonds and passing to stationarity proves comparison of connection probabilities.

## 3. The exterior network

Start with a complete rooted binary tree of height $H\ge1$ rooted at $z$, with $q=2^H$ leaves. Each leaf $v$ is the dock of one ring. The root will be joined to the reservoir by one bridge. Every other tree vertex then has degree three after the ring attachments.

A cap is $K_4$ with one edge subdivided once. Its new vertex has degree two, and a bridge from that port to a path site raises both degrees by one. A capped site is a path vertex with its own separate cap. For each integer $k\ge2$, an encoding cell $B_k$ consists of two distinct ports joined by two internally disjoint paths of length $k$, with every internal path vertex capped. Each of the two ports has degree two inside the cell.

A ring at $v$ is a fixed list of these encoding cells followed by $n\ge2$ separate capped sites forming a spacer. Connect $v$ to the first left port, successive right and left ports to one another, then the last right port to the first spacer site, consecutive spacer sites to one another, and the last site back to $v$. For an empty encoding list, connect $v$ directly to the first spacer site. All these connectors are single edges. The condition $n\ge2$ ensures simplicity even when the list is empty. All non-root vertices have degree three, and attaching the reservoir makes the root trivalent. The common integer $n$ can grow after fixing all lists. All edges have the same coupling.

For two spins at the ports of an isolated zero-field network, summing over the other spins gives a positive constant times $1+b\,ss'$, where $b$ is the pair correlation. Summing through a series connection multiplies the transmissions, and two parallel factors with the same transmission $a$ give transmission $2a/(1+a^2)$. Each single connector has transmission $u$. A single-ended cap contributes a constant at zero field, by spin reversal. Thus
$$
  X=u^2,\qquad a_k=u^k,\qquad
  f_k(u)=u\,\frac{2a_k}{1+a_k^2}=\frac{2u^{k+1}}{1+u^{2k}},\qquad
  P_j(u)=u^{n+1}\prod_k f_k(u)^{m_{jk}}.                           \tag{2}
$$
Here $m_{jk}$ is the number of $B_k$ cells in ring $j$, and $P_j$ is the transmission of that ring cut at the dock. All these quantities are strictly between zero and one. For fixed $I$ and fixed lists, $P_{\max}=\max_j P_j\to0$ uniformly as $n\to\infty$. Write $P_{\min}=\min_j P_j$.

Label the sheets of a cover over each vertex. Every oriented edge then carries a permutation of the sheets, with the inverse on reversal. Gauge the tree edges to identities by relabeling. An individual restriction to an encoding cell or to a spacer cap is called trivial if it splits as $d$ copies. Equivalently all sheet permutations along closed walks inside the cell are identities, by gauging a spanning tree in the cell. A ring with only trivial encoding cell and spacer cap restrictions is called clean. Its transmission factors join dock sheet $a$ to dock sheet $\pi_j(a)$, for a single permutation $\pi_j$. Conversely, any such permutation can be realized by putting it on one connector. If all rings are clean and the reservoir restriction is trivial, the cover is classified by the tuple of permutations up to simultaneous conjugation. It is connected precisely when the group they generate acts transitively. Indeed, a spanning tree gauge leaves only the ring returns and the internal cell and reservoir generators. In this case all internal generators are identities.

## 4. A uniform penalty for a twisted cell or cap

Use $c=\cos(\pi/(2d))$, and choose constants
$$
 \eta=1-\frac{1}{2d^2},\qquad \gamma=\frac{c^2+\eta}{2},
 \qquad c^2<\gamma<\eta<1 .
$$
Here $\sin(\pi/(2d))\ge1/d$ by concavity of sine on $[0,\pi/2]$.
They depend only on $d$. In the exterior cover $Y$, obtained by deleting the reservoirs and their bridges, mark the $d$ lifts of $z$. Let $R_Y$ be the largest root from Section 2. In this section take $u$ sufficiently close to one, depending only on $d$. For any fixed $I$, tree and encoding lists, and all sufficiently large $n$, every exterior containing a twisted encoding cell or spacer cap satisfies
$$
                      R_Y^2\ge 4\gamma u^{2H}P_{\min}.             \tag{3}
$$
There is no restriction on the twists elsewhere in that exterior.

It suffices to find a row at a dock whose off-diagonal correlation sum in the isolated lifted ring is at least $4\gamma P_{\min}$. Keep that ring and the $d$ disjoint tree paths from the corresponding docks to $z_1,\ldots,z_d$, deleting all other edges. Each central correlation is then the corresponding dock correlation multiplied by the attenuation of two tree paths, as expressed by
$$
 \langle\sigma_{z_i}\sigma_{z_j}\rangle_{\rm reduced}
      = u^{2H}\langle\sigma_{v_i}\sigma_{v_j}\rangle_{\rm ring}.
$$
Section 2.3 and (1) then give (3).

If any encoding cell is twisted, some pair of its left port lifts is connected within the cell cover, by a nontrivial closed walk based at the left port. Lift a fixed path from the dock through the encoding prefix to those two port lifts. The two resulting dock lifts are distinct and joined by a walk of bounded length, independent of $n$. This remains true if previous cells are twisted, since any fixed lifted path induces a bijection of its endpoint fibers. The fixed encoding lists and $d$ bound the length by some $K$, using a simple path inside each finite lifted cell. Independent $u$-bond domination gives dock correlation at least $(\min I)^K>0$. This implies (3) for large $n$.

We may therefore suppose all encoding cells are untwisted. Choose any nontrivial spacer cap restriction, and delete all other spacer caps together with their bridges. By Section 2.3 this can only decrease the dock pair correlations. There remain two clean arms between the dock and the site of the chosen cap. Write $a,b$ for their positive transmissions, so $ab=P_j=:P$. Label the lifts of the site first via the left arm from the dock and then via the right arm. Write their spins as $L_i$ and $R_i$ in these respective labelings. These are the same $d$ spins in two orders. In particular
$$
                        L_k=R_{f(k)}
$$
for some bijection $f$ determined by the two arms.

### 4.1. An exact positive lower bound at the dock

Let $\mathbb E_0$ be expectation on the $d$ site lifts with the selected cap lifts and bridges, at zero field, and let $d_{ij}$ be a dock correlation on the reduced lifted ring. At fixed site spins, a dock spin $s_i$ contributes two factors $(1+a s_i L_i)(1+b s_i R_i)$. Summing over the independent dock variables gives, for $i\ne j$,
$$
 d_{ij}=
 \frac{\mathbb E_0[(a L_i+b R_i)(a L_j+b R_j)
                         \prod_{k\ne i,j}(1+abL_kR_k)]}
      {\mathbb E_0\prod_k(1+abL_kR_k)}.
$$
Every term after expanding the numerator has nonnegative expectation by Section 2.3. Bounding the denominator pointwise gives
$$
 d_{ij}\ \ge\
 \frac{a^2\mathbb E_0 L_iL_j+b^2\mathbb E_0 R_iR_j+
       ab(\mathbb E_0 L_iR_j+\mathbb E_0 L_jR_i)}
      {(1+ab)^d}.                                                  \tag{4}
$$
In particular opposite directed cross terms on a single unordered pair may both be counted.

### 4.2. The selected cap

A pair $A=\{i,j\}$ of site lifts belongs to the same connected component of the lifted site with its cap. Indeed, a nonidentity closed walk inside the cap based at the port joins two distinct port lifts, and the bridges attach them to distinct site lifts. This lifted system has $6d$ vertices. The two site lifts are connected by a simple path of at most $6d-1$ edges. For $d\le D$ and $u>u_D$, Bernoulli's inequality gives
$$
               u^{6d-1}\ge1-6d(1-u)>\eta .                         \tag{5}
$$
Indeed $6d(1-u)<6\cdot10^{-6} e_d/d<1/(2d^2)$, using $e_D\le e_d\le10^{-d}$. The sequence decreases since $e_{d+1}/e_d=(d/(d+1))^d/10$. By independent bond domination, $\mathbb E_0 L_iL_j\ge\eta$. Put $A'=f(A)$. The identical-spin relation between the two orderings gives
$$
 \begin{aligned}
 \mathbb E_0 L_i L_j&=\mathbb E_0 R_{f(i)}R_{f(j)}\ge\eta,\\
 \mathbb E_0 L_k R_{f(k)}&=1 &&(1\le k\le d),\\
 \mathbb E_0 L_k R_\ell&\ge\eta &&(k\in A,\ \ell\in A').
 \end{aligned}                                                    \tag{6}
$$

### 4.3. Row counting, including partial overlaps

Apply (4)–(6), using units of $\eta P/(1+ab)^d$. The pair on $A$ contributes at least $\lambda=a^2/P$ to the rows of both its endpoints. The pair on $A'$ contributes at least $b^2/P=1/\lambda$ to both its endpoint rows. In addition each **distinct ordered nonloop** term $k\to\ell$ in the union of
$$
              \{k\to f(k):1\le k\le d\}\quad\text{and}\quad
              \{k\to\ell:k\in A,\ \ell\in A'\}
$$
contributes at least one to the rows of both endpoints. These three types of contributions come from separate summands of (4).

* If $A\cap A'\ne\varnothing$, use a shared vertex. It has both pair contributions and at least one nonloop outgoing and one nonloop incoming term in $A\times A'$. These directed terms are distinct even when their unordered pairs coincide. Its row is at least $\lambda+1/\lambda+2\ge4$.
* If $A\cap A'=\varnothing$ and $\lambda\ge1$, use a vertex $k$ of $A$. It has two nonloop outgoing terms to $A'$ and one incoming term from $f^{-1}(k)$, which is different from $k$ since $f(k)\in A'$. Its row is at least $\lambda+3\ge4$.
* If the sets are disjoint and $\lambda<1$, use a vertex $k$ of $A'$. It has two incoming terms from $A$ and one outgoing nonloop term to $f(k)$, since $f^{-1}(k)\in A$. Its row is at least $1/\lambda+3>4$.

Here $ab=P\le P_{\max}\to0$. The maximum dock row therefore exceeds $4\gamma P$ for large $n$, uniformly in every choice of the lifted permutations, proving (3).

## 5. Clean rings and exact candidate roots

In a clean exterior, integrate each ring by (2). What remains are $d$ independent tree copies at zero field, reweighted by the product of factors
$$
                  1+P_j s_{j,i}s_{j,\pi_j(i)}
$$
over every ring $j$ and every sheet $i$, with $s_{j,i}$ the spin of dock $j$ on sheet $i$. Fixed points give constants and may be dropped. Construct a multigraph on the sheets with one undirected edge for every directed pair $i\to\pi_j(i)$ with $\pi_j(i)\ne i$, retaining multiplicities. It is connected exactly when the tuple is transitive. Each moved sheet of each permutation contributes degree two, even on a two-cycle. Hence if the cover is connected, either some sheet has degree at least four or all degrees are two. In the latter case each sheet is moved by exactly one permutation. The supports of nonidentity permutations are disjoint, and connectedness forces precisely one nonidentity permutation, a single $d$-cycle.

### 5.1. Excluding higher degrees

Suppose a sheet $i$ has degree at least four. In the reweighted expression for an off-diagonal central correlation $c_{i\ell}$, expand the numerator and retain the terms linear in the factors corresponding to edges between $i$ and $\ell$. All other terms are nonnegative by Section 2.3. A retained term from ring $j$ contributes exactly $u^{2H}P_j$, by independence of the two tree copies and their length-$H$ root-to-dock correlations. The denominator is at most $(1+P_{\max})^{dq}$. Summing this row and applying (1) gives
$$
 R_Y^2\ge\frac{4u^{2H}P_{\min}}{(1+P_{\max})^{dq}}
       \ge 4\gamma u^{2H}P_{\min}                                 \tag{7}
$$
for sufficiently large $n$, uniformly on $I$. The exponent is fixed before $n$ is increased.

### 5.2. A single $d$-cycle

For a fixed active ring $j$, all $d$-cycles are conjugate, giving a single cover class. Distinct choices of active ring give different classes because simultaneous conjugation preserves the positions of identity permutations. Put $P=P_j$ and $b=u^H$. The only nonconstant factors occur on a cycle of dock spins $s_1,\ldots,s_d$, with cyclic weights $1+P s_i s_{i+1}$. When $d=2$ the two parallel factors are both present. Conditional on these spins, the tree copies are independent and the mean of the central spin of copy $i$ is $b s_i$. Thus the central polynomial is proportional to
$$
 \sum_{s_1,\ldots,s_d}\prod_{i=1}^d(x+i_{\rm c} b s_i)(1+P s_i s_{i+1})
 =\operatorname{tr} T(x)^d,\qquad
 T_{s,s'}(x)=(x+i_{\rm c} b s)(1+Pss'),
$$
where $i_{\rm c}=\sqrt{-1}$ distinguishes the imaginary unit from the index. The proportionality constant is positive and independent of $x$. Here
$$
 \operatorname{tr}T=2(1+P)x,\qquad
 \det T=4P(x^2+b^2).
$$
For real $x$, the elementary two-by-two trace recursion gives
$$
 \operatorname{tr} T^d=2(\det T)^{d/2}
 \mathcal T_d\!\left(\frac{(1+P)x}{2\sqrt{P(x^2+b^2)}}\right),
$$
where $\mathcal T_d(\cos t)=\cos(dt)$ is the Chebyshev polynomial. The inner argument is strictly increasing from a value below $-1$ to a value above $1$ as $x$ ranges over the real line. All $d$ roots are therefore simple. The largest is
$$
 R_j=\frac{2bc\sqrt{P_j}}
               {\sqrt{(1+P_j)^2-4c^2P_j}},
 \qquad c=\cos\frac{\pi}{2d}.                                      \tag{8}
$$
At a fixed $u$ this is strictly increasing in $P_j$, with strictly positive derivative since
$$
 \frac{d}{dP}\frac{P}{(1+P)^2-4c^2P}
   =\frac{1-P^2}{((1+P)^2-4c^2P)^2}>0.
$$
For large $n$, the ring of minimum $P_j$ has
$R_j^2<4\gamma b^2 P_{\min}$, uniformly on $I$, since $c^2<\gamma$. Together with (3) and (7) this proves that the only minimizers of $R_Y$ are precisely the single-cycle classes on the rings of smallest $P_j$. Their $R_j$ tend uniformly to zero as $n\to\infty$.

## 6. Encoding a finite sequence of crossings

Choose $H\ge1$ with $q=2^H$ at least the number of distinct labels. Identify labels with different rings. The remaining rings will be inactive. In the variable $X=u^2$, choose a rational point $\xi_\ell$ inside the image of each window, in increasing order. For each used label $j$, define a polynomial
$$
 Q_j(X)=s_j\prod_{\substack{1\le\ell\le m\\
                 j\in\{j_{\ell-1},j_\ell\}}}(X-\xi_\ell),
 \qquad s_j\in\{-1,1\}.
$$
Choose the sign so that $Q_j$ is negative on the first interval exactly for the initial label, and positive there for all other used labels. An empty product is one. For unused rings put $Q_j=1$. At each knot exactly the two indicated polynomials change sign. Hence on every interval there is precisely one negative polynomial, belonging to the desired label. At a knot the two indicated polynomials vanish with nonzero opposite slopes and every other polynomial is strictly positive. Multiply all polynomials by a common positive integer to obtain
$$
                        Q_j(X)=\sum_{\ell=0}^{m} q_{j\ell} X^\ell,
                        \qquad q_{j\ell}\in\mathbb Z .
$$

Put $F_k=\log f_k$ for $k\ge2$. The second forward difference satisfies
$$
 D_k=F_k-2F_{k+1}+F_{k+2}
   =-\log(1+X^k)+2\log(1+X^{k+1})-\log(1+X^{k+2}).
$$
For every fixed $0\le\ell\le m$, as $K\to\infty$,
$$
 \frac{-D_{K+\ell}}{X^K(1-X)^2}\longrightarrow X^\ell
 \quad\hbox{in } C^1(X(I)).                                       \tag{9}
$$
Indeed the numerator equals $X^{K+\ell}(1-X)^2+O(X^{2(K+\ell)})$, with derivative error $O((K+\ell+2)X^{2(K+\ell)-1})$, by the expansion of $\log(1+y)$ and its derivative at zero. After division the error and its derivative tend to zero uniformly because $X(I)$ is a compact subinterval of $(0,1)$.

For a given $K\ge2$, express
$$
 -\sum_{\ell=0}^m q_{j\ell}D_{K+\ell}
                    =\sum_{k=K}^{K+m+2} v_{jk} F_k
$$
with signed integer coefficients. Add the same nonnegative integer $b_k$ to every $v_{jk}$ at each $k$, so $m_{jk}=v_{jk}+b_k\ge0$. Realize these cell counts in each encoding list. Equation (2) gives
$$
 \frac{\log P_j-(n+1)\log u-\sum_k b_k F_k}
      {X^K(1-X)^2}
       \longrightarrow Q_j(X)
       \quad\hbox{in } C^1(X(I)).                                 \tag{10}
$$
The numerator on the left is independent of $n$. The subtraction and division are common to all labels and the divisor is strictly positive.

Choose a small closed neighborhood of every knot inside its assigned window in the $X$ variable. The two intended polynomials are uniformly below all others on that neighborhood, their difference has derivative of fixed nonzero sign there, and that difference has opposite signs at the two endpoints. On the compact complement of the interiors of these neighborhoods the gap to the runner-up is positive. All these inequalities persist for (10) at sufficiently large fixed $K$. Thus the transmissions have exactly the required minima and exactly one transverse tie per window. Transversality is preserved when passing back to $P_j$, since at a tie the derivative of a common multiplier is multiplied by a vanishing difference, and $dX/du=2u>0$.

Fix such lists, then take $n$ large enough for Sections 4 and 5. By (8) the minimizing central roots have the same labels and transverse ties. Their associated phases
$$
                \theta_Y^*(\beta)=\operatorname{arccot} R_Y(\beta)
                     \ \in(0,\pi/2]                               \tag{11}
$$
are maximized by the same labels, with the two-way crossings still transverse. Here $\operatorname{arccot}$ takes values in $(0,\pi)$. For a connected exterior, $R_Y>0$ by (1) and a positive-probability open path between marked vertices. The small-root limit of all single-cycle classes lets us require, by further increasing $n$, that each of their phases exceed $5\pi/12$ uniformly on $I$.

## 7. A large trivalent reservoir

The comparison so far used a field on the root lifts alone. We now obtain the prescribed ordering with the same field at every vertex. We need a reservoir with two properties. A twist inside it must force an early zero, and a trivial restriction must induce a common change of phase with controllable derivative.

### 7.1. Geometry and connectivity

Triangulate the surface of the cube $[0,L]^3$, for integer $L\ge3$, by unit squares divided along one diagonal each. The spherical dual is simple and cubic because distinct triangles share at most one edge and each triangle has three distinct neighbors. Subdivide one dual edge once, obtaining a graph $\mathcal R_L$ on $M=12L^2+1$ vertices, with one degree-two port $r$. Add the bridge $rz$ to finish the base. Its spherical dual before attachment, denoted $\mathcal D_L$, is the original triangulation with one duplicated edge. At a noncorner vertex there are at most four grid edges and four diagonals, and at a corner at most three of each. Including the duplicate gives maximum degree at most nine and thus every face of $\mathcal R_L$ has length at most nine. The dual has no loops, and a pair of parallel edges may form a cycle of length two.

For independent bond percolation on $\mathcal R_L$ with parameter at least $u^d$, any two fixed vertices $v,w$ satisfy
$$
 \Pr(v\not\leftrightarrow w)
 \le \epsilon_d(u):=
  2\sum_{\ell\ge2}(4\ell+5)^3[9(1-u^d)]^\ell
       \longrightarrow 0\quad(u\uparrow1),                         \tag{12}
$$
uniformly in $L$. Here and below $u$ is taken sufficiently near one that the series converges. To prove the estimate, if $v,w$ are disconnected the closed edge boundary of the open component of $v$ is an even dual subgraph. Decompose it into edge-disjoint simple cycles. A primal path from $v$ to $w$ crosses the cut an odd number of times, so some cycle separates them.

We give details of the cycle count. Embed primal vertices at triangle centroids and $r$ at the subdivided edge midpoint, with edges drawn through common side midpoints. Draw the doubled side of the dual as two nearby arcs inside the incident triangles so each crosses just one corresponding primal half-edge. The coordinate span of each dual edge is then at most two in each coordinate and every dual vertex has integer coordinates. A dual cycle of length $\ell$ fits in a box of spans at most $2\ell$. Enlarge that box by one in all directions. If $L>2\ell+2$, the complement of this enlarged box on the cube surface is connected. For each coordinate there is a face perpendicular to its axis and disjoint from the box. These three faces meet at a corner. From any point outside the box keep one witnessing coordinate and one surface boundary coordinate fixed and move a remaining coordinate to the chosen face. This stays outside the box on the surface, including when the two fixed coordinates coincide. Thus one of $v,w$ lies in the enlarged box. Every vertex of the cycle is then within sup distance $2\ell+2$ of $v$ or $w$. If $L\le2\ell+2$ this last claim holds automatically. At most $2(4\ell+5)^3$ starting vertices and at most $9^\ell$ walks per start suffice. Each required set of $\ell$ closed edges has probability at most $(1-u^d)^\ell$, proving (12).

### 7.2. Any nontrivial restriction forces an early zero

We claim that if $d\le D$, $u>u_D$ and the full cover has $N\le e_D M/20$ vertices outside its lifted reservoir, every nontrivial reservoir restriction forces
$$
                        \tau<\frac{\pi}{3M}.                       \tag{13}
$$
The exterior is arbitrary in this claim.

A nontrivial restriction has some face of nonidentity monodromy. Indeed, gauge a primal spanning tree to the identity. The dual edges complementary to that tree form a spanning tree of faces. Euler's formula gives the edge count and any dual cycle would separate primal vertices and obstruct the primal tree. If all facial permutations were identities, peeling leaves of the dual tree would force each remaining label to be the identity. Fix a vertex $v$ of a nonidentity face and let $J$ be the sum of the $d$ spins over $v$. Write $S$ for the total spin of the full graph under its zero-field law.

Use the independent $u$-bonds dominated by the bond law of Section 2.3. Mark a reservoir edge open when all $d$ of its lifts are independently open in this coupling. The resulting projected bonds are independent of one another with parameter $u^d$. If a projected path joins $v$ to $w$, the sum of spins above $w$ equals $J$, since the path bijects the two fibers preserving spins. Thus
$$
       \mathbb E|S/M-J|\le 2d\,\epsilon_d(u)+N/M .                 \tag{14}
$$
Also, a lift of the nonidentity facial walk joins two different lifts of $v$. The corresponding correlation is at least $u^{9d}$, for instance by opening all projected edges of that face. By (1) the central polynomial for the $d$ spins above $v$, under the full spin law, has largest root at least $u^{9d/2}$. Its characteristic function $\mathbb E e^{ihJ}=\sin^d h\,p(\cot h)$ therefore has a zero in
$$
             [\,\pi/(2d),\ \operatorname{arccot}(u^{9d/2})\,].
$$
The lower endpoint follows since $|J|\le d$ and the real part of the integrand is strictly positive for smaller nonnegative $h$.

Here is a quantitative argument that remains valid for nearly multiple roots. Under the chosen threshold,
$$
 \epsilon_d(u)\le 10^6 d^2(1-u)^2
             \le 10^{-6} e_D^2/D^2,\qquad
 u^{9d/2}>0.9.
$$
Indeed $1-u^d\le d(1-u)$, the leading coefficient $2(13)^3 9^2$ in (12) is less than $4\cdot10^5$, and the successive-term ratio is bounded by $(17/13)^3 9d(1-u)<1/2$. The second inequality for the power follows from Bernoulli's inequality. Thus the indicated zero $h_*$ of $F_v(h)=\mathbb E e^{ihJ}$ is below $\operatorname{arccot}(0.9)$. Write $F(h)=\mathbb E e^{ihS/M}$. By (14),
$$
  |F(h)-F_v(h)|\le 2(2d\,\epsilon_d(u)+N/M)<e_D/3
                     \quad(0\le h\le\pi/3).
$$
To see that $F_v$ subsequently has appreciable absolute value, take
$x_j=3/5+3j/(10d)$ for $0\le j\le d$, and $h_j=\operatorname{arccot} x_j$. All these phases are strictly between $h_*$ and $\pi/3$, and $\sin h_j>2/3$. The $d$-th finite difference of the monic degree-$d$ polynomial $p$ on this mesh equals $d!(3/(10d))^d$, so
$$
 \max_j |p(x_j)|\ge d!\left(\frac{3}{20d}\right)^d,
 \qquad
 \max_j |F_v(h_j)|\ge e_d\ge e_D.
$$

If the full characteristic function had no positive zero below $\pi/3$ in $h$, it would be positive and nonincreasing up to every $h_j$. Indeed apply Section 2.1 to all vertices and group opposite nonzero roots $\pm\lambda_j$ of the resulting diagonal polynomial. For zero-root multiplicity $b$,
$$
 F(h)=\cos^b(h/M)
       \prod_j\big(1-(1+\lambda_j^2)\sin^2(h/M)\big).
$$
Every factor is positive and nonincreasing before the first zero in this range. But $F(h_*)<e_D/3$ and some $|F(h_j)|>2e_D/3$, a contradiction proving (13).

### 7.3. A common phase when the restriction is trivial

For a trivial reservoir restriction, each root lift carries its own copy of $\mathcal R_L$. The full cover is connected if and only if its remaining exterior $Y$ is connected. Given a covering equivalence of exteriors, the extension to their trivial reservoir attachments exists by relabeling the copies across the bridges.

In one isolated zero-field reservoir set
$$
             U=\frac{\sigma_r}M\sum_{v\in\mathcal R_L}\sigma_v .
$$
By (12) and Section 2.3, $|U|\le1$ and
$\mathbb E|1-U|=1-M^{-1}\sum_v\langle\sigma_r\sigma_v\rangle\le\epsilon_d(u)$.
Set $h=Mt$. At fixed root spin $s$, summing over one copy and its bridge, including the field on that root, gives a positive constant $Z_{\mathcal R_L}(0,\beta)\cosh\beta$ times
$$
 w_s(h)= e^{ish/M}\big(\mathbb E\cos(hU)+isu\,\mathbb E\sin(hU)\big).
                                                                    \tag{15}
$$
This follows by spin reversal and expansion of the bridge weight. Write $w_+(h)=\rho(h)e^{i\theta(h)}$ with continuous phase starting at zero, and put $g=e^{-ih/M}w_+$. Uniformly on $0\le h\le2$,
$$
 |g-e^{ih}|\le2\epsilon_d(u)+1-u,\qquad
 |\partial_hg-ie^{ih}|\le3\epsilon_d(u)+1-u.
$$
The first estimate follows from $|e^{ix}-e^{iy}|\le|x-y|$ on the real line and the second from the same estimate and $|U|\le1$. The threshold from Section 1 gives $1-u\le10^{-7}$ and $\epsilon_d(u)\le10^{-6}$ for $d\le D$, by Section 7.2. Then $\rho>0.999$, and
$$
 \left|\partial_h\theta-1-\frac1M\right|
 \le\frac{5\epsilon_d(u)+2(1-u)}{1-2\epsilon_d(u)-(1-u)}
 <10^{-5}.
$$
In particular for $M\ge1000$, the phase is strictly increasing, reaches $\pi/2$ before $h=2$ and satisfies $|\theta(h)-h|<0.003$. Let $h_L(\theta,\beta)$ denote the inverse in this range.

## 8. Preserving crossings with a uniform field

### 8.1. Uniform control of the inverse phase

We prove $h_L/M\to0$ in $C^1$ on $[0,\pi/2]$ times the compact interval of couplings corresponding to $I$. Only the coupling derivative requires work. Let $E$ denote the sum of edge spin products in the isolated reservoir, $x=e^{-2\beta}$, and
$$
 Q(H;x)=\sum_{\substack{A\subseteq E(H)\\ \deg_A(v)\ {\rm even\ for\ all}\ v}}x^{|A|}
$$
for an induced subgraph $H$ of the dual $\mathcal D_L$, where the sum includes the full edge set if admissible. Disagreement edges form an even dual subgraph by facial parity. Conversely each even dual subgraph determines exactly two spin configurations. Fix one spin and propagate signs along paths, changing sign upon crossing a selected dual edge. The result is path independent because the facial boundaries span the cycle space of the sphere graph, as seen by summing the faces on one side of each simple cycle modulo two. Consequently
$$
 Z_{\mathcal R_L}(0,\beta)=2 e^{\beta|E(\mathcal R_L)|}Q(\mathcal D_L;x),
 \qquad \operatorname{Var}_\beta(E)=4(x\partial_x)^2\log Q(\mathcal D_L;x).
                                                                    \tag{16}
$$

For complex $|x|\le1/36$, induction over induced subgraphs gives nonvanishing and
$$
             \left|\frac{Q(H;x)}{Q(H-v;x)}-1\right|\le\frac12 .
$$
The empty graph has value one. Otherwise separate the component of $v$ in an even edge set, obtaining
$$
 Q(H;x)=Q(H-v;x)+
       \sum_\gamma x^{|E(\gamma)|}Q(H-V(\gamma);x)
$$
over nonempty connected even edge sets containing $v$, with their incident vertices. If $\ell=|E(\gamma)|$, then $\ell\ge2$, $|V(\gamma)|\le\ell$ and there are at most $9^\ell$ choices by following an Euler tour from $v$, distinguishing parallel edges. Induction applied to successive vertex deletions in $H-v$ bounds each quotient $Q(H-V(\gamma);x)/Q(H-v;x)$ in modulus by $2^{\ell-1}$. The total deviation is at most
$\sum_{\ell\ge2}(9|x|)^\ell 2^{\ell-1}\le1/4$, completing the induction.

Add the principal logarithms of the successive deletion ratios to define the analytic logarithm vanishing at zero. Its modulus is at most $|V(\mathcal D_L)|\log2$, by the absolute series for $\log(1+w)$ on $|w|\le1/2$. From (16) and Cauchy's coefficient bound,
$$
 \operatorname{Var}_\beta(E)
 \le 4 |V(\mathcal D_L)|\log 2\sum_{\ell\ge1}\ell^2(36x)^\ell=O(M)
$$
uniformly because $x=(1-u)/(1+u)\le10^{-7}$ and $|V(\mathcal D_L)|=6L^2+2$.

At fixed $h$, $g=\mathbb E G$ with $G=\cos(hU)+iu\sin(hU)$ of modulus at most one. Differentiating,
$$
 \partial_\beta g=\mathbb E[G(E-\mathbb E E)]+i(1-u^2)\mathbb E\sin(hU).
$$
Cauchy–Schwarz gives $\partial_\beta g=O(\sqrt M)$. Hence $\partial_\beta\theta=\operatorname{Im}(\partial_\beta g/g)=O(\sqrt M)$. The uniform lower bound on $\partial_h\theta$ now yields
$$
 0\le h_L\le2,\quad
 \partial_\theta h_L=O(1),\quad
 \partial_\beta h_L=O(\sqrt M).
$$
This proves the required $C^1$ convergence of $h_L/M$ to zero, including the derivative at fixed $\theta$.

### 8.2. Uniform comparison of all first phases

Fix the finite exterior after the choices of Sections 3–6. Let $S_z$ be the sum of the $d$ marked spins and $T_Y$ the sum of the remaining exterior spins. By (15), after division by positive factors including $\rho^d$, the full partition function in the common phase coordinate is exactly
$$
 F_{Y,L}(\theta,\beta)=
   \mathbb E_{Y,\beta}\exp\big(i\theta S_z+i(h_L/M)T_Y\big).
$$
The expectation is a finite sum with smooth weights. On the compact phase and coupling rectangle, Section 8.1 gives
$$
 F_{Y,L}\longrightarrow f_Y(\theta,\beta)
           =\mathbb E_{Y,\beta}e^{i\theta S_z}
           =\sin^d\theta\,p_Y(\cot\theta)
 \quad\hbox{in } C^1,                                              \tag{17}
$$
using continuous extension at $\theta=0$. All functions are real by spin reversal. There are finitely many exterior covers up to the specified equivalence. Each connected one has a simple limiting first root (11) in $(0,\pi/2)$ by Section 2.2. Its phase derivative at the root is negative because the diagonal polynomial is monic with a simple largest root, and $\cot\theta$ is decreasing.

Compactness gives a small tube around each such root graph, lying strictly inside the rectangle in phase, on which the phase derivative is uniformly negative. The function $f_Y$ has a strictly positive minimum between zero and the lower tube boundary and is uniformly negative on the upper boundary. By (17) both signs and the derivative bound persist for large $L$. Thus $F_{Y,L}$ has its true first phase $\theta_{Y,L}$ uniquely inside this tube. Shrinking the tubes proves uniform convergence of first phases to (11). The formula
$$
 \frac{d\theta_{Y,L}}{d\beta}
      =-\frac{\partial_\beta F_{Y,L}}{\partial_\theta F_{Y,L}}
                    (\theta_{Y,L},\beta)
$$
and (17) prove convergence in $C^1$ for every connected exterior simultaneously.

The limiting phases of the winning single-cycle classes exceed $5\pi/12$, whereas the phase at $h=\pi/3$ is at most $\pi/3+0.003$. Thus for all sufficiently large $L$, those classes have first angles above $\pi/(3M)$. Taking also $N/M\le e_D/20$ excludes every nontrivial reservoir restriction by (13).

Finally, choose small disjoint closed neighborhoods of the limiting top ties from Section 6 inside their assigned windows. In each, the two intended phases are uniformly above all other phases, and their difference has a derivative of fixed nonzero sign with opposite function signs at the endpoints. On the compact complement of the interiors of these neighborhoods, the winning phase gap is strictly positive. By the proved $C^1$ convergence all these strict comparisons hold for large $L$. There is exactly one transverse top tie per window with the required winners between them. The common map $t=h_L(\theta,\beta)/M$ is strictly increasing in phase. At a tie, the derivative of the difference of the actual first angles equals that of the corresponding phases times the positive factor $\partial_\theta h_L/M$, since the common partial derivative with respect to $\beta$ cancels. This proves transversality for the original angle and completes the theorem.

## 9. Order of choices and scope

Choose $D$ first, fixing the threshold in Section 1. Next choose the compact interval, the word and the windows. Choose the binary tree height, signed polynomial scores, then $K$ and the nonnegative encoding counts. Increase the common spacer length $n$ until all comparisons in Sections 4–6 hold. Only then fix the exterior and increase $L$ to transfer these strict comparisons and crossings. The encoding formula (2) is independent of the degree. At each of the two enlargement steps take the maximum of the finitely many requirements for $d=2,\ldots,D$, yielding a single base for all the specified degrees. None of the estimates require one reservoir size to control unboundedly many exteriors.

The base is planar. A subdivided $K_4$ can be embedded with its port on the outer face. The two paths in each encoding cell form a cycle, and all caps fit in separate small neighborhoods of their attachment sites. Each ring is obtained by replacing edges of a cycle in disjoint neighborhoods by these two-path cells and attaching caps. It can be drawn at its dock in a separate neighborhood of a leaf of a plane tree. The subdivided sphere dual is planar with its port incident with a possible outer face and can be joined by the final bridge. Planarity is asserted only for the base.

This construction uses a graph with bridges and can be very large. The connectedness requirement concerns the full cover. The result gives prescribed orders and windows of exchange, without prescribing the precise real coordinates of the exchanges. It does not assert a classification for smaller couplings or for bridgeless or highly connected bases.

## 10. A polynomial threshold using an external phase inequality

The preceding explicit proof is independent of this refinement. With [Watanabe, Lemma 11.2(i) and (iv)](https://arxiv.org/html/2612.02542v1#S11.Thmtheorem2), the simultaneous theorem also holds on any compact interval
$$
                   I\subset\big(1-10^{-6}/D^3,\,1\big).
$$
For this remark only, put $a=1-u<10^{-6}/D^3$, $2\le d\le D$. Then $6da<1/(2d^2)$, so (5) holds. In (12) the same geometric-series bound gives
$\epsilon_d(u)\le10^6d^2a^2\le10^{-6}/D^4$.
Here $a\le1.25\cdot10^{-7}$, so $(5\epsilon_d+2a)/(1-2\epsilon_d-a)<10^{-5}$ in Section 7.3 and $x=a/(2-a)<10^{-7}$ in Section 8.1. It suffices to replace the proof of (13).

For a connected finite ferromagnetic graph $G$ and a vertex $v$, let
$\chi_v=\sum_{w\in V(G)}\langle\sigma_v\sigma_w\rangle$ at zero field. Before the first uniform positive zero, let $\psi_v(t)$ be the continuous argument starting at zero of the partition sum restricted to $\sigma_v=+1$ in the common field $it$. Its real part before taking the argument is half the positive full partition sum by spin reversal, hence $\psi_v(t)<\pi/2$. The common field vector is in Watanabe's first zero-free region for $0\le t<\tau_G$. His Lemma 11.2(i) gives a derivative of one with respect to the field angle at $v$ itself, and part (iv) bounds each other field-angle derivative below by its zero-field pair correlation with $v$. Summing along the common direction gives
$$
             \psi'_v(t)\ge\chi_v,\qquad
             \tau_G\le\frac{\pi}{2\chi_v}.
$$
This use of the cited inequality concerns a single graph with positive couplings and does not assume the covering conjecture.

For a nontrivial reservoir restriction, fix a lift $v$ moved by the nonidentity face of Section 7.2, and let $v_0$ be its projection. In the projected independent bonds, the whole face is open with probability at least $1-9(1-u^d)$. For each fixed reservoir vertex $w$, the joint probability of that event and $v_0\leftrightarrow w$ is at least $1-9d a-\epsilon_d(u)$. On this event, the open component of $v$ contains at least two distinct lifts of $w$, since the face joins $v$ to another lift of $v_0$ and a path to $w$ transports these two lifts bijectively. Thus by the connection representation
$$
 \chi_v\ge 2M(1-9d a-\epsilon_d(u))>\tfrac32 M.
$$
The preceding bound implies $\tau_G<\pi/(3M)$ for every such connected cover, independent of the exterior size. All later comparisons and the final choice of $L$ then apply unchanged.
