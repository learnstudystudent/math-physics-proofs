# Binomial inequalities and Lee–Yang zeros

[中文入口](README.md) · [Checks and environments](checks/README.md) · [Licensing](NOTICE.md)

This repository contains anonymous research manuscripts, formal proofs and executable checks. OpenAI Codex assisted with derivations, programming, literature checks and writing. The manuscripts await independent peer review. No claim of research priority is made.

## Manuscripts

1. **[Sharp thresholds, persistence and fluctuations for inward truncations of rising-binomial squares](manuscripts/inward_persistence/inward-threshold.pdf)** · [Source](manuscripts/inward_persistence/inward-threshold.tex) · [Algorithm](manuscripts/inward_persistence/threshold.py). For a fixed positive shift $c$ take $n=b+c$ and truncate $\sum_j\binom{n+j}{j}^2 q^j$ at $j=b$. Keep $c$ fixed in the three adjacent rows. The manuscript addresses two [questions in the earlier supplement](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L302-L310). It proves that the passing rows form a terminal interval and gives at most two candidates for its first row. It also studies transcendence and distribution. The [two-row audit](row_1000_audit/verify_rows.py) at $c=1000$ checks each of the two rows without assuming the global threshold statement.
2. **[Prescribed changes of the optimal cover for the first Lee–Yang zero](manuscripts/unbounded_switches/optimal-covers.pdf)** · [Source](manuscripts/unbounded_switches/optimal-covers.tex) · [Small graph generator](manuscripts/unbounded_switches/build_graph.py). The manuscript constructs one finite simple planar cubic base for a prescribed finite word of maximizing connected cover classes, simultaneously for $2\le d\le D$. The coupling $u=\tanh\beta$ ranges over a compact interval inside $(1-10^{-6}/D^3,1)$. The base may have bridges. Crossings occur inside disjoint windows and can differ across degrees. The very large example is specified symbolically. This paper compares covers with each other. [Watanabe's general conjecture](https://arxiv.org/html/2612.02542v1#Thmmainconjecture1) compares a cover with its base and remains outside this claim.
3. **[Two thresholds for the first Lee–Yang zero of a doubled cycle](precedence_review/switch-note.pdf)** · [Source](precedence_review/switch-note.tex) · [Exact finite checks](precedence_review/verify.py). The note addresses the scaling question in [OP-2912](https://rainwangphy.github.io/aftd-platform/problems/#OP-2912). For connected three-sheeted covers of the doubled triangle the maximizing class changes at $q\approx1.69687514$. The specific pair crosses later at $q\approx3.00550937$, with $q=e^{2J}$. Cover equivalence fixes all base vertices and edges here.

These arguments combine written proofs with arithmetic or computational checks. They have no end-to-end Lean formalization. The [earlier cubic graph census](research_screen/) uses a different equivalence convention that allows base automorphisms. It enumerates 30,045 connected three-lift classes over 27 connected simple cubic bases with at most ten vertices. The twelve-vertex example is a construction.

## Formal results and earlier work

- [Ordinary binomial powers](formal/franel/OrdinaryClass.lean) and [rising binomial powers](formal/rising/RisingClass.lean) are classified by exponent and row. See [sources](formal/SOURCES.md) and [prior work](formal/AUDIT.md) for previous proofs and limits on novelty.
- [Sun's all-exponents assertion in Conjecture 1.1(i)](https://arxiv.org/html/2505.02767v4#S1) has known counterexamples. The rising-binomial difference has degree-two coefficient $-499140$ at $(m,n)=(5,7)$ and $-2999950$ at $(4,23)$. See [Qiping Zhou](https://mathoverflow.net/a/513542) and [Shivam Patel](https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p). Our [companion archive](https://github.com/learnstudystudent/sun-cubic-proof) includes the detailed arithmetic and an alternative cubic proof. Its main Lean files are reused in the rising project.
- [Finite ferromagnetic graphs](formal/ising/IsingFast.lean) and [the sharp three-vertex case](formal/ising/IsingThreeEnd.lean) include root separation and extremal results. Statements concern finite systems.

## Run the checks

From the repository root with Python 3.10 or newer, use the first command for small examples or the second for standard-library checks. To run the full Python suite, install the pinned packages in an isolated environment and run the last command. The census can take tens of minutes or longer. Do not use optimized Python.

~~~console
python -B examples.py
python -B verify.py
python -m pip install -r requirements.txt
python -B verify.py --full --workers 4
~~~

For Lean 4.36.0 with all six checkers on the executable path, use the first command below. To rebuild the Lean sources, prepare the pinned Mathlib environment in each of the three projects before using the second command. See [formal replication notes](formal/README.md).

~~~console
python -B formal/verify_all.py --terms
python -B formal/verify_all.py --rebuild
~~~

The [literature search](precedence_review/README.md) records a time-limited review through 16 December 2026. Please credit the original sources when citing known results. For this archive cite the relevant title and exact Git revision. Original code is under [MIT](LICENSE) and original text and figures are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party materials retain their own terms.
