# 研究方向审查　孙智伟猜想、重复结果与保留价值

**审查日期为 2026 年 12 月 16 日（北京时间）。本文记录当时的评审意见。公开版已修订三次幂稿的摘要和先例说明。**

**决定**　原问题已被证伪。两类二项式的核心正面定理也有早于本机匿名稿的公开材料。停止以“首次解决孙智伟猜想”为目标推进这两条线。把本机成果保留为复证、逐行细化和可重放的程序证明。原英文稿应先补文献、重写摘要和贡献说明，再决定是否值得投稿。物理分支独立归档。

## 1　哪句话被否定

[孙智伟在 MathOverflow 的原提问](https://mathoverflow.net/questions/479301/on-the-polynomials-sum-k-0n-binomnkkm-qk)只问上升二项式对所有整数 $m\ge 2$ 是否逐系数成立。下文写成

$$
R_n^{(m)}(q)=\sum_{k=0}^{n}\binom{n+k}{k}^{m}q^k,\qquad
D_n^{(m)}(q)=R_{n-1}^{(m)}R_{n+1}^{(m)}-(R_n^{(m)})^2.
$$

[Qiping Zhou 的答复](https://mathoverflow.net/questions/479301/on-the-polynomials-sum-k-0n-binomnkkm-qk#513542)给出 $m=5,n=7$。本机直接提取次数 2，计算只需三行的前三个系数。

$$
[q^2]D_7^{(5)}=28^5+63^5+45^5-2\cdot36^5-64^5=-499140<0.
$$

这一个整数足以否定全称命题。孙智伟随后在答复下讨论 $m=2,3,4$ 和 $q=1$ 时的数值问题。[Shivam Patel 的公开推导](https://mathdb.com/p/lbc3ab2b3f1d/sun-s-q-log-convexity-conjecture-for-binomial-sums-and-the-p)给出了 $m=4,n=23$ 的二次项 $-2999950$。代入 $q=1$ 只考察系数之和，负系数不能单独否定它。该追问也已有[Zixuan He 的公开记录](https://doi.org/10.5281/zenodo.25033455)和[另一份公开推导](https://github.com/FlareZ123/sniper/blob/main/problems/sun-binomial-q-log-convexity/im-results/rising-numerical-logconvex-agent16.md)。

[论文第 4 版猜想 1.1](https://arxiv.org/html/2505.02767v4) 把多个不同命题放在同一编号下。(i) 第一句换成普通二项式 $\binom nk^3$，起点为 8。(i) 第二句才是原网页问题。(ii) 中的 $S_n^{(m)}$ 又换成双重求和。这个反例使 (i) 作为合取命题为假，也使整个猜想作为合取命题为假。但它只判掉了一条断言。我们的两个单和定理都不涉及 (ii)。

## 2　已有材料与本机成果的对照

| 本机结论 | 公开材料 | 审查意见 |
| --- | --- | --- |
| 上升二项式 $m=2,3$ 的每个非恒定支撑系数严格为正，所有 $m\ge4,n\ge23$ 二次项为负 | [2026-11-22 存档](https://doi.org/10.5281/zenodo.24438493)及[数学稿和代码](https://github.com/janahesse580-star/sun-binomial-q-log-convexity)已给出这些结论 | 早期英文稿的定理 1 与高次幂结论重合。不能称为首证。存档将正面部分的书面证明、精确计算和部分 Lean 形式化区分开来 |
| 上升三次幂逐系数非负 | [QNcm7Qef8A 的 Lean 源码](https://github.com/QNcm7Qef8A/sun-cubic-q-log-convexity/blob/main/SunCubicProof.lean) 中的 `SunCubic.fullPolynomial` 量化所有中心和次数 | 已有端到端非负性陈述。其所述环境重建限制见[原说明](https://github.com/QNcm7Qef8A/sun-cubic-q-log-convexity)。本机的严格性、导出与回放更便于逐项审核，不能据此声称第一次形式化 |
| 上升平方 | [偏移截断的平方项目](https://github.com/raqeraw1215/shifted-binomial-squares-lean)中取偏移量零即可得到非负性。另有 [Zixuan He 的存档](https://doi.org/10.5281/zenodo.24807847)及 [FlareZ123 的公开记录](https://github.com/FlareZ123/sniper/tree/main/problems/sun-binomial-q-log-convexity) | 有公开先例，偏移截断也有人研究 |
| 高次幂的首次失败行及其后永久失败 | [Takeyama 的表格](https://github.com/sntntHb/sun2026-conj1-1-disproof)列出了多个关键负值。[CoPEER 的 fails_at_three](https://github.com/qqliu/CoPEER/blob/105523fdaf018b62eaf2883347724dfe79935611/mathematics/extensions/09_sun_qlogconvex/SunQLogConvex.lean)覆盖 $m\ge11,n=3$ | 个别负值已有先例。本机把此前每行的全系数正性及此后每行的负项合并为充要条件。未确认整张表的首发权。下节评估其增量 |
| 普通三次幂从第 8 行开始、内部严格正、中心 8 的二次项为 $-84$ | [2026-12-01 存档](https://doi.org/10.5281/zenodo.24703522)、[定义](https://github.com/xxxxx119/franel-q-log-convexity/blob/main/Franel/Definitions.lean)与[主定理](https://github.com/xxxxx119/franel-q-log-convexity/blob/main/Franel/Main.lean)均可查 | 结论、严格范围、最早起点和 Lean 形式化都有直接先例。保留为另一套证明 |
| 普通平方和更高整数幂 | [Chen 等](https://arxiv.org/abs/0810.2247)已证明平方非负性。[11 月公开稿第 1 节](https://github.com/janahesse580-star/sun-binomial-q-log-convexity/blob/main/sun-binomial-powers-proof-zh.tex)已给出所有 $m\ge4,n\ge5$ 的反例 | 补完少数行、严格范围和形式化有复核价值，优先级低 |
| 猜想 1.1(ii) | [双重求和项目](https://github.com/QNcm7Qef8A/sun-double-binomial)说明其有限归约及未完成核验。[另一项目](https://github.com/FlareZ123/sniper/tree/main/problems/sun-binomial-q-log-convexity)报告了部分范围 | 本机证明包没有解决它。某个项目尚未完工也不能推出全球未解决。继续前应另做完整检索和资源评估 |

## 3　精确分界还需要多少数学

假设已知文献中上升族 $m\ge4,n\ge23$ 的统一负性。剩余工作可以缩到很小，单独复核见 [compare_rows.py](compare_rows.py)。这条短推导用来衡量增量，本机正式 Lean 证明另从定义出发，并未假设文献为真。

1. 对 $m\ge4$，中心 1 的两个非恒定系数是 $3^m-2\cdot2^m$ 与 $6^m-4^m$。中心 2 的四项依次为 $2^m+4^m-2\cdot3^m$、$10^m-9^m+8^m-2\cdot6^m$、$2(20^m-18^m)$、$40^m-36^m$。幂函数严格凸且 $8^3>2\cdot6^3$，故六项都严格为正。
2. 在 $3\le n\le22,4\le m\le10$ 的 140 个格子直接做整数卷积。30 个格子共有 574 个支撑内非恒定系数，全部为正。另 110 个格子的二次项为负。
3. 对剩下的任意 $m\ge11$，仍只需 $3\le n\le22$。令 $A=\binom{n+1}2, B=\binom{n+2}2, C=\binom{n+3}2, D=n(n+2), E=(n+1)^2$。二次项等于 $A^m+C^m+D^m-2B^m-E^m$。逐一检查这 20 个 $n$，均有 $E^{11}-A^{11}-C^{11}-D^{11}\ge292311528610>0$。由于 $A/E,C/E,D/E$ 均在 $[0,1)$，三项的幂和随指数递减，所以每个 $m\ge11$ 都失败。
4. 由此，指数 4、5、6、7 至 10、11 及以上的首次失败中心依次为 23、7、5、4、3，后续行均失败。普通族在 $n=2,3,4$ 也只需检查三个整数。保持第 3 步的幂比思路，改取 $A,B,C$ 分别为 $\binom{n-1}2,\binom n2,\binom{n+1}2$，且 $D=n^2-1,E=n^2$。四次幂的三个正余量依次为 94、1168、4830。幂比论证补齐这三行。

**评价**　逐行分类适合做补充命题或形式化案例，增量不足以单独支撑“首次解决重要猜想”的定位。不能把 76 个导出目标累计成 76 个新发现。

## 4　证明方法和投稿取舍

**早期三次幂稿。** 早期存档与本机稿都先对称化二项式卷积，再加入离散差分，并处理截断端点。公开稿把偶次余项分成四、六、八次矩，另行吸收三个负单项式。本机稿在中心保留一个正平方，用三个固定展开处理内部与端点。差别值得以明确的公式、适用范围和复算代价展示，单靠不同写法无法认定方法创新。原英文稿第 7 节的正实参数比值极限是另一个推论，当前工作没有核定其优先权，亦未将其计入 Lean 定理。

**普通三次幂稿。** 公开稿按次数 $d\le14$ 和 $15\le d\le n$ 分区，再作反射。本机稿把二次项单列，按一对求和下标的差分区。两者都用望远镜求和与有限多项式正性证书。结论重合，具体代数组织有别。

**统计物理。** [李–杨圆定理](https://doi.org/10.1103/PhysRev.87.410)和单根性已有[原研究](https://arxiv.org/abs/1211.2376)与[简化证明](https://arxiv.org/abs/1407.5991)。本机证明针对有限铁磁图的弦长、导数界和三顶点极值。一般界随固定正阈值下的顶点数增大而迅速变小，三顶点极值可由三次多项式分解得到。未确认该界在文献中首次出现或优于已有估计。它不解决热力学极限相变，也不处理[图覆盖下第一个零点的位置猜想](https://arxiv.org/abs/2612.02542)。它和二项式稿没有定理依赖关系，单独保留。

**原英文稿的修改意见。** 摘要中 “This settles the cubic case” 容易让读者误以为首次解决。建议将贡献表述改为下列两句，并在引言明确援引前述 11 月存档、上升三次幂 Lean 项目、后续平方和三次幂预印本、Zhou 和 Patel。原始档案未改动。

> We give an alternative certificate for the known strict coefficientwise log-convexity of the truncated rising-binomial cubes. Our Lean development checks the support, strict signs and the uniform obstruction for higher integer powers directly from polynomial definitions.

**建议**　暂停把当前稿作为首证投出。如果以形式化和复现为目标，可保留程序，集中说明与已有证书的差异。若以原创数学为目标，先拿到一条既有定理不能直接推出、具有清楚意义的命题，记录公开文献已覆盖的范围及最接近的方法，再决定是否投入证明工作。无需继续扩充算例数量。

## 5　审查边界

查阅了原论文、MathOverflow 问答和评论、MathDB、GitHub 公开项目、Zenodo 的 DataCite 记录及相关预印本，核对了具有代表性的定义、定理签名、证明分区和归档日期。本机原稿的 Git 提交日期为 2026-12-15 UTC，晚于上述主要公开材料。日期可说明此前已有公开陈述，不能从日期推断双方代码来源。未在本机执行外部仓库的任意脚本或全面重建他人的依赖。公开稿可能仍有错误，形式化完成度以逐项对照为准。检索会遗漏未索引材料，不能据此签发首创证明或查重百分比。

本机重建和六种程序的检查记录仅覆盖包内自己的证明项。此处仅记录 12 月 16 日审查时的结论。
