# 数学与统计物理文献说明

**优先权和范围请先读[研究方向审查](AUDIT.md)。** 此次补充了先前遗漏的公开预印本和形式化先例。

## 普通二项式族

- Zhi-Wei Sun. [A family of polynomials and related congruences and series](https://doi.org/10.3934/fcnt.2026009). 参见 [arXiv v4](https://arxiv.org/html/2505.02767v4) 猜想 1.1(i) 第一句及[原提问](https://mathoverflow.net/q/479301)。序列从下标 8 开始，因此第一个要检查的三行是 8、9、10。本文把中心行记为 n。`Franel.sun_first` 直接用非负偏移写出问题，`Franel.threshold` 证明这一界精确。
- W. Y. C. Chen, R. L. Tang, L. X. W. Wang and A. L. B. Yang. [The q-Log-convexity of the Generating Functions of the Squares of Binomial Coefficients](https://arxiv.org/abs/0810.2247) (2008)。普通二项式平方的非负性已有证明。本包独立构造相邻差分，证明了正系数的严格范围及唯一内部零系数。
- xxxxx119. [Coefficient positivity for cubic Franel polynomials](https://doi.org/10.5281/zenodo.24703522) (2026-12-01)。[项目说明](https://github.com/xxxxx119/franel-q-log-convexity)给出了同一个立方定理、严格范围、边界反例和 Lean 形式化。[另一项目](https://github.com/FlareZ123/sniper/blob/main/problems/sun-binomial-q-log-convexity/im-results/franel-complete-agent22.md)也给出相同陈述。
- `Ordinary.rows` 对每一行分类，`Ordinary.classification` 同时允许任意非负整数指数和任意起点。三次幂的构造借鉴上升二项式的校正思路，普通二项式的截断、正性区域和系数推导均另行证明。尚不主张三次幂、分类定理或证明方法的优先权。

## 上升二项式族

- Zhi-Wei Sun. [A family of polynomials and related congruences and series](https://www.aimsciences.org/article/doi/10.3934/fcnt.2026009). Frontiers in Combinatorics and Number Theory 2 (2026), 1–22. [arXiv v4](https://arxiv.org/html/2505.02767v4) 的猜想 1.1(i) 第二句是本包对应的命题。第一句的二项式是普通的 n 选 k，(ii) 则是另一种双重求和。
- [MathOverflow 提问 479301](https://mathoverflow.net/q/479301) 及 [Qiping Zhou 的反例](https://mathoverflow.net/a/513542)。m=5、n=7 的二次项为 −499140。本文不主张首次否定原全称猜想。
- [Shivam Patel 关于高次幂的 MathDB 讨论](https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p) 给出四次幂因式分解与固定指数的渐近障碍，参见式 (6) 至 (16)。这是网络讨论。本文通过整数归纳单独证明所有 m≥4 在同一 n≥23 范围失败。
- 此处所用的三次幂证明及高次幂统一障碍证明取自[较早的三次幂证明包](https://github.com/learnstudystudent/sun-cubic-proof)。`SunCubic.lean`、`Statement.lean`、`Bridge.lean`、`Results.lean`、`Sharpness.lean` 及三次幂复算程序与保存的版本逐字节比较。平方分支复用其卷积证明框架，校正项和分组证书重新构造。变量替换和系数选择在探索阶段参考了数值优化，最终定理仅使用整数、有理数及形式多项式运算。
- 目标 `Paper.classification` 量化所有非负整数指数，不能推广理解为对任意实数指数的刻画。`Paper.failure` 说的是从同一行起的二次项符号，不声称每个指数的最早失败行都相同。扩展版 `Rising.permanent_failure` 与 `Rising.explicit_rows` 证明各个指数的精确分界和此前每一行的正性。

- janahesse580-star. [两项正例及高次幂障碍](https://doi.org/10.5281/zenodo.24438493) (2026-11-22) 与[公开材料](https://github.com/janahesse580-star/sun-binomial-q-log-convexity)。所附文稿第 1 节还涉及普通族所有 m≥4、n≥5 的负性。此记录早于本机匿名稿。
- [上升三次幂的 Lean 证明](https://github.com/QNcm7Qef8A/sun-cubic-q-log-convexity)、[Zixuan He 的两种幂次预印本](https://doi.org/10.5281/zenodo.24807847)与[平方偏移项目](https://github.com/raqeraw1215/shifted-binomial-squares-lean)分别有不同范围的正面先例。更多公开负值和正式目标的区别见 [审查表](AUDIT.md)。

## 有限铁磁伊辛图

- T. D. Lee and C. N. Yang. [Statistical Theory of Equations of State and Phase Transitions. II. Lattice Gas and Ising Model](https://doi.org/10.1103/PhysRev.87.410). Physical Review 87, 410 (1952)。李–杨圆定理来源。
- A. Sinclair and P. Srivastava. [Lee-Yang theorems and the complexity of computing averages](https://arxiv.org/abs/1211.2376)，尤其定理 1.1 与 3.2。连通铁磁图的严格导数结论已有先例。
- P. Srivastava and M. Szegedy. [A simplified proof of a Lee-Yang type theorem](https://arxiv.org/abs/1407.5991)，[全文](https://www.tifr.res.in/~piyush.srivastava/docs/lee-yang-proof.pdf)。定理 1 与 2、式 (1) 至 (2) 和引理 3 说明边界非零性与单点拆分。本包用负自旋集合记变量，交换两个自旋标签保持一元配分函数不变。
- 本包的定量部分是可由给定图参数计算的两个量。先对每个固定点的剩余顶点次序提取连乘积，再由两个零点间的带中心二次余项得到弦长估计。程序直接验证形式导数和任给次序的距离不等式。另有无需枚举配置的下界、三顶点的精确平方距离、达到类内下界的路径及取等条件。相应不等式的优先权、已有界的强弱比较及其发表价值尚需领域审阅。未把物理模型的有限图陈述表述成对实验、无限图或热力学极限的证明。

## 基础依赖

导出的证明项采用 Lean 4.36.0 所附工具。参阅 [Lean 版本](https://github.com/leanprover/lean4/releases/tag/v4.36.0) 与 [Mathlib 源码](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。`third-party/manifest.json` 保存上游依赖版本，Cli 单独附许可，aesop、batteries、importGraph、LeanSearchClient、plausible、proofwidgets 和 Qq 的相同许可副本为 `Packages.txt`。
