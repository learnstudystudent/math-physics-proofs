# 二项式系数不等式与李–杨零点

[English guide](ENGLISH.md) · [两篇研究稿的中文导读](manuscripts/guide/Milestones_zh.pdf) · [反例与前人工作](formal/AUDIT.md) · [复算记录](checks/README.md) · [许可与署名](NOTICE.md)

这个仓库集中提供两类数学研究材料。组合数学部分研究哪些二项式多项式逐系数满足对数凸性。统计物理部分研究有限铁磁伊辛图的零点间距，以及改变耦合时，哪一个连通覆盖的第一个正零点出现得最晚。

**已公开的反例、形式化复证和待评审的新稿分开列出。** 各文稿保留匿名署名。OpenAI Codex 参与推导、编程和写作。尚未经过独立同行评审。另一个仓库 [sun-cubic-proof](https://github.com/learnstudystudent/sun-cubic-proof) 保存三次幂专稿、两种模块化证书和完整导出。

## 先跑一个例子

在本仓库根目录用 Python 3.10 或更高版本运行以下命令。第一条只用标准库，第二条用 SHA-256 核对本版文件。

~~~console
python -B examples.py
python -B verify.py --hash-only
~~~

[小程序](examples.py)直接把三行多项式相乘，先得到两个负系数 $-499140$ 和 $-2999950$。它还给出一个有负系数、却在每个正实数处取正值的例子，并用有理数夹住两个不同的物理临界点。这里的有限计算便于理解命题，完整证明见对应文稿。

## 研究目录

| 问题 | 文稿与代码 | 证明范围 |
|---|---|---|
| 内移截断后，某一行通过，下一行还会失败吗？ | [英文稿，20 页](manuscripts/inward_persistence/inward-threshold.pdf) · [LaTeX](manuscripts/inward_persistence/inward-threshold.tex) · [中文推导](manuscripts/inward_persistence/Proof_zh.md) · [算法](manuscripts/inward_persistence/threshold.py) | 稿件给出持续性、两候选行界、渐近常数、格点波动与分布。含精确计算，解析步骤待独立审阅。 |
| 同一基图上，最优连通覆盖可以按指定顺序更换吗？ | [英文稿，14 页](manuscripts/unbounded_switches/optimal-covers.pdf) · [LaTeX](manuscripts/unbounded_switches/optimal-covers.tex) · [中文提要](manuscripts/unbounded_switches/Proof_zh.md) · [构图程序](manuscripts/unbounded_switches/build_graph.py) | 给定有限层数范围、有限顺序及互不相交的窗口。基图为允许含桥的有限简单平面三正则图。解析构造待独立审阅。 |
| 双重边环的两个首零何时相交？何时全局最优者更换？ | [英文短稿，4 页](precedence_review/switch-note.pdf) · [LaTeX](precedence_review/switch-note.tex) · [整数计算](precedence_review/check_all_couplings.py) · [第二种复算](precedence_review/independent_sympy.py) | 双重边环的两图交叉公式与极限。另对双重边三角形全部连通三层覆盖分类。 |
| 三层覆盖的最优接线最早何时改变？ | [有限图报告，17 页](research_screen/Cubic_covers_zh.pdf) · [完整程序与表格](research_screen/) · [交叉检查](research_screen_audit/) | 穷举不超过十个顶点的 27 类连通简单三正则基图、30,045 类连通三层覆盖。十二顶点给出两次切换的构造。 |
| 普通二项式与上升二项式分别在哪些行通过？ | [普通族](formal/reports/Franel_audited_zh.pdf) · [上升族](formal/reports/Rising_rows_audited_zh.pdf) · [Lean 分类](formal/) | 对非负整数指数逐行判定。已知正例和反例均标明先例。 |
| 仅给出有限图参数，能否控制根间弦长？ | [中文证明，9 页](formal/reports/Ising_exact_zh.pdf) · [一般界](formal/ising/IsingFast.lean) · [三顶点极值](formal/ising/IsingThreeEnd.lean) | 有限铁磁图的导数、弦长和三顶点取等条件。相关命题有 Lean 证明。 |

### 孙智伟猜想里哪些断言已被否定

令 $R_n^{(m)}(q)=\sum_{k=0}^n\binom{n+k}{k}^m q^k$，$D_n^{(m)}=R_{n-1}^{(m)}R_{n+1}^{(m)}-(R_n^{(m)})^2$。若 $D_n^{(m)}$ 每个系数都非负，称中心行 $n$ 通过。

[猜想 1.1(i) 第二句](https://arxiv.org/html/2505.02767v4#S1)要求对所有整数 $m\ge2$、$n\ge1$ 都通过。[Qiping Zhou](https://mathoverflow.net/a/513542)给出 $m=5,n=7$ 时的负二次项。[Shivam Patel](https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p)给出四次幂障碍，$m=4,n=23$ 也失败。[手算及原始出处](https://github.com/learnstudystudent/sun-cubic-proof/blob/main/COUNTEREXAMPLES.md)列出完整代入过程。上升族的二次幂和三次幂正性同样有[在先稿](https://doi.org/10.5281/zenodo.24438493)。

| 整数指数 $m$ | 2、3 | 4 | 5 | 6 | 7 至 10 | 11 及以上 |
|---|---|---|---|---|---|---|
| 首次失败中心行 | 全部通过 | 23 | 7 | 5 | 4 | 3 |

[Rising.explicit_rows 与 Rising.permanent_failure](formal/rising/RisingClass.lean)给出充要条件和分界以后的负二次项。普通族把系数换成 $\binom nk^m$，三次幂整列的最早起始下标是 8，对应最早需要检查的中心是 9。[普通族总定理](formal/franel/OrdinaryClass.lean)和[先例说明](formal/SOURCES.md)给出细节。这些命题均未解决猜想 1.1(ii) 的双重求和。

### 内移截断与相邻两行

令 $n=b+c$，用 $\binom{n+k}{k}^2$ 作系数，只取 $0\le k\le b$，其中 $b,c$ 为正整数。保持 $c$ 固定，在 $b-1,b,b+1$ 三行上作同样的乘积差。前人的[补充稿末段](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L302-L310)提出持续性与最优常数问题。

本稿的结论是通过的行恰构成终段 $b\ge T(c)$。令 $Y=Ac^2+Bc$，其中 $A\approx29.323669394478$，$B\approx-4.429349746155$。稿件给出

$$
\lfloor Y-9/8\rfloor+1\le T(c)\le\lceil Y-3/10\rceil.
$$

实际取整使用严格区间。[算法说明](manuscripts/inward_persistence/Algorithm_zh.md)解释为何 $c\ge12$ 时至多检查较小候选行中的两个移动系数。可读取[前 2,000 个结果](manuscripts/inward_persistence/last-2000.csv)，或在本机计算。

~~~console
python -B manuscripts/inward_persistence/threshold.py 12 45 100 1000
~~~

[另一套推导与整行复核](row_1000_audit/)独立检查 $c=1000$ 的相邻两行。$b=29319239$ 只有次数 $58625246$ 的系数为负，$b=29319240$ 的 $58638480$ 个非常数支撑系数全部为正。要判定其后所有行，还须读主稿的持续性证明。

### 两种不同的切换

双重边三角形三层覆盖的最大首零点在 $q\approx1.69687514$ 时更换所属类。两张指定图之间的交叉却在 $q\approx3.00550937$。这里 $q=e^{2J}$。[短稿](precedence_review/switch-note.pdf)把这两个问题分开，后者对应 [AFTD OP-2912](https://rainwangphy.github.io/aftd-platform/problems/#OP-2912) 的一组参数。计算中基图的每条边都固定，1,250 种连通接线归为 235 类、25 个配分多项式。

一般构造使用 $u=\tanh\beta$。预先给出有限上界 $D$，在 $(1-10^{-6}/D^3,1)$ 内选取非退化紧区间和分离窗口，同一张基图可供 $2\le d\le D$ 的各层使用。各层的切换点允许不同。一般构造按固定基图上的同构识别覆盖，早期有限图枚举还允许基图自同构。程序仅生成小图，超大构造由公式和界描述。三个方向都没有证明[一般 Watanabe 猜想](https://arxiv.org/html/2612.02542v1#Thmmainconjecture1)。

## 复现与引用

默认检查不联网、不装包、不启动 Lean。完整 Python 复算包括耗时的有限图枚举。使用标准 Python 环境，关闭优化选项以保留断言。

~~~console
python -B verify.py
python -m pip install -r requirements.txt
python -B verify.py --full --workers 4
~~~

已备 Lean 4.36.0 可运行以下两条命令。第一条需要六个检查器。第二条另需准备 Mathlib，详见[形式化复现说明](formal/README.md)。

~~~console
python -B formal/verify_all.py --terms
python -B formal/verify_all.py --rebuild
~~~

[复算记录](checks/README.md)列出覆盖范围与输入。[2026 年 12 月 16 日文献核查](precedence_review/review_zh.md)是有时间边界的检索记录，无法确立全球首证。早期筛选稿保留当时的研究进度，后续结论以英文主稿为准。

引用请给出作品标题、所用 Git 提交或发行版以及引文原始出处。原创程序采用 [MIT](LICENSE)，原创论文、图表和说明采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。第三方依赖保留上游许可，详见 [NOTICE](NOTICE.md)。
