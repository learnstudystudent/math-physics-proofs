# 文献、候选方向与优先权核查

核查日期为 2026 年 12 月 16 日（北京时间）。仅向公开来源检索已有题名、作者、对象与关键词，研究稿和证明包保存在本机。下列仓库与预印本代表公开主张，未逐个重放其他作者的完整证明。与期刊发表状态分开处理。

## 统计物理

1. Y. Watanabe，[A Covering Conjecture for the First Lee–Yang Zero of the Ferromagnetic Ising Model](https://arxiv.org/html/2612.02542v1)，arXiv:2612.02542v1。猜想 1 与第 1.4 节界定覆盖比较问题，定理 A、B、C、E 给出已经处理的范围。定理 B 的条件是首角至少为 π/4。注 7.28 与命题 9.16 分别涉及小图范围和弱耦合匹配多项式极限。四、六顶点简单三正则基图的基本比较已落在小圈秩范围内，本稿仍计算其最佳常数与最大类。
2. F. Camia, J. Jiang, C. M. Newman，[Monotonicity of Ursell Functions in the Ising Model](https://arxiv.org/abs/2207.12247)，定理 2 给出首个正零点的单调性。另参见[勘误稿](https://arxiv.org/abs/2611.09151)。本稿只有近均匀耦合推广引用此单调性。
3. T. D. Lee, C. N. Yang，[Statistical Theory of Equations of State and Phase Transitions. II. Lattice Gas and Ising Model](https://doi.org/10.1103/PhysRev.87.410)，Physical Review 87 (1952), 410–419。场变量的单位圆性质用于保证首正角存在，并用于连续性论证。
4. [Lee–Yang zeros on covers of K₃,₄](https://github.com/aon253286-design/Lee-Yang-Werner/blob/04ab73b50f00d1635d4afdc9ed947d9dcf93e755/README.md)。该项目写明，等耦合时的 112 个连通三层接线类中，单边三循环是唯一最大类。其目标与本文逐温度排序最为接近。K₃,₄ 有七个顶点，含四度顶点。
5. [另一份 K₃,₄ 研究记录](https://github.com/Kazeshima/solved-problems/tree/f05fa6436bf60bf9a03dc0c082e96f0cbdf8b6c6/problems/ising-k34)。该版本声称在指定的七顶点图族上处理了任意正耦合和任意有限层数。鉴于已有相当强的公开主张，单独重复 K₃,₄ 的基本不等式优先级低。
6. Z. He，[Temperature reversals of early Lee–Yang zero counts in graph covers](https://doi.org/10.5281/zenodo.25181048)。由 DataCite 公开摘要核对，未据全文评估优先权。该题比较覆盖图在基图首零点之前的零点个数。本研究固定基图，比较覆盖图之间的首零点最大值和实现者。不同统计量仍可能共用方法，投稿前应核对全文。

7. [彼得森图全均匀耦合三层覆盖](https://github.com/sparklesviii23/solved-conjectures/blob/3b39133b086f8af0c0389de94a9bb5571f43e6bf/research/lee-yang-covering/research/lyj07-petersen-alltemperatures.md)及[研究日志](https://github.com/sparklesviii23/solved-conjectures/blob/3b39133b086f8af0c0389de94a9bb5571f43e6bf/research/lee-yang-covering/RESEARCH-LOG.md)。公开研究记录声称，当 qₑ = exp(−2Jₑ) 的极差不超过 1/100 时，彼得森图的非平凡三层覆盖严格提前。此条件包含全部均匀耦合。日志还报告至多八顶点的简单、无三角形、最大度至多三的基图在任意正耦合下的基本比较，包含立方体。因而至少这些图的基本比较应视为已有相关主张。本文关注最优正切比和覆盖之间的逐温度次序。
8. [Watanabe’s first Lee–Yang zero under covers](https://github.com/andyst-dev/conjecture-hunting/blob/e7bac065dbb8967c787eab51a97093b84ec91ee2/cases/watanabe-first-zero/CASE.md)，2026-12-03。公开研究记录为立方体和 K₄,₄ 的四个指定覆盖给出两条特定边权可独立变化的检验，并报告 1,536 次离散比较。本稿未将立方体作为从未被研究的特例。

**本轮区分的目标**　等耦合下所有至多十顶点连通简单三正则基图的三层覆盖、首零点正切比最优常数、最大类精确改变一次或两次所需最小基图阶数及相应切换点的有理区间。未证明 Watanabe 的一般猜想，未给出违反该猜想的例子。

## 组合数学

1. Z.-W. Sun，[A family of polynomials and related congruences and series](https://arxiv.org/html/2505.02767v4)。须区分猜想 1.1(i) 中不同的多项式族、全称幂次断言和固定幂次的子问题。另见[公开反例材料](https://github.com/sntntHb/sun2026-conj1-1-disproof)。
2. 令 Fₙ(q) 的第 i 个系数为 binom(n+i,i)⁵，i 从 0 到 n。在 n = 7 时，F₆F₈ − F₇² 的二次项系数为 28⁵ + 45⁵ + 63⁵ − 2·36⁵ − 64⁵ = −499140。只需这一项，即可否定对应的全幂次非负断言。该计算未涉及三次幂。
3. [三次幂公开项目](https://github.com/QNcm7Qef8A/sun-cubic-q-log-convexity)和[同题 Zenodo 记录](https://doi.org/10.5281/zenodo.24807847)已出现。在核对各自版本、首次公开时间和贡献差异前，不把独立三次幂推导称为首证。[另一项双二项式工作](https://github.com/QNcm7Qef8A/sun-double-binomial)的有限归约与全量形式化须分别判断，此处没有用对方程序作为正确性担保。
4. R. Shi, D. Chen, Z. Yu，[A sharp threshold for coefficientwise log-convexity of shifted rising-binomial squares](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/main.tex)。主稿处理向外截断。本文只研究内移量为正的情形。
5. [Inward truncations of rising-binomial squares 原文](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex)及[中文说明](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/Inward-ZH.md)。以提交 b284eb41 为参照。补充稿给出 T(c) ≤ 128c²，以及 c ≥ 150 时 T(c) > 29c²。其末节明确留下尖锐渐近常数和通过后是否持续的问题。本稿使用其卷积思想，保留已有方法的出处，另外推导临界带、格点修正和充分大内移量的持续性。

## 检索范围与局限

公开检索包括 arXiv、GitHub、Zenodo / DataCite、MathOverflow 及网页索引。对题名、作者、猜想编号和近邻对象交叉查询，检索词包括 “first Lee–Yang zero”, “covering conjecture”, “3-lifts”, “cubic graphs”, “pentagonal prism”, “maximizer”, “temperature reversal”, “inward truncations”, “shifted rising-binomial squares”, “coefficientwise log-convexity” 等。对最近邻结果查阅原文或公开项目说明，只有摘要的单独标注。一次较窄的 GitHub 检索触发限流，之后通过公开网页、仓库自述和指定提交的正文交叉复核，补充了第 7、8 项。

查新不能覆盖未公开稿、未被索引的代码和所有题名变体。以上只支持保留两个具体研究方向。不能据此宣称世界首次、已经正式解决整项猜想、或达到某一刊会的录用标准。匿名稿中的计算和推导均需按正文边界理解。
