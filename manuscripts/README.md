# 两项研究的匿名稿与本地复算包

**公开研究稿 · 原稿日期为 2026 年 12 月 16 日**

建议先看 [9 页中文导读](guide/Milestones_zh.pdf)，再按问题打开英文稿。两个目录可分别阅读。两个方向均待独立同行评审。请参阅[在先工作核查与双重边环附记](../precedence_review/README.md)及[许可说明](../NOTICE.md)。

| 方向 | 论文和中文材料 | 最值得核对的论断 |
|---|---|---|
| 组合数学 | [20 页英文稿](inward_persistence/inward-threshold.pdf) · [原始 LaTeX](inward_persistence/inward-threshold.tex) · [主证明](inward_persistence/Proof_zh.md) | 对每个正内移量，通过的行构成终段。二次式给出至多两个候选行。最优常数是超越数。 |
| 统计物理 | [14 页英文稿](unbounded_switches/optimal-covers.pdf) · [原始 LaTeX](unbounded_switches/optimal-covers.tex) · [中文证明提要](unbounded_switches/Proof_zh.md) | 任意给定有限顺序与分离窗口，可在同一张基图上同时为预设范围的层数实现全体连通覆盖的最优者交替。 |

## 1　最短验证路径

以 Python 3.12.7 完成复算。下列命令在此文件所在目录运行。核验代码只读归档并在需要时使用系统临时目录，不调用网络，不自动安装软件。

~~~text
python -B verify_package.py --hash-only
python -B verify_package.py
python -B verify_package.py --full
python -B verify_package.py --full --sample
~~~

- 第一条逐项验证 [SHA256SUMS](SHA256SUMS)，可检测文件缺失或改动。完整性校验无法独立证明作者身份和优先权。
- 第二条增加小型阈值计算、CSV 计数、物理稿的编码验证和有限模型校验，只用标准库。
- 第三条增加数学稿的 9 项证书与检查、直接按原始定义计算两项大整数，以及物理稿的构图检查。依赖 SymPy 与 NetworkX。当前测试版本列于 [requirements.txt](requirements.txt)。
- 末条已包含以上步骤。它还会在临时目录重新生成 2000 行 CSV 并逐字节对比，用另一套不导入生成器的程序逐项验证整数表。临时目录在正常退出时自动清理。为降低计算负荷可追加 --serial，主证书内部仍最多并行 3 个进程。
- 不安装额外包也可以单独运行 python -B verify_package.py --sample。若电脑上的命令为 python3，把示例中的 python 改为 python3。完整计算可能需要数分钟，取决于机器和软件环境。

只重放一项时可使用以下命令。

~~~text
python -B inward_persistence/threshold.py 12 45 100 1000 10000 100000
python -B inward_persistence/raw45.py
python -B inward_persistence/verify_all.py
python -B inward_persistence/audit_sample.py
python -B unbounded_switches/verify_covers.py
python -B unbounded_switches/build_graph.py
~~~

## 2　数学稿的证明结构

固定正整数 $c,b$，令 $n=b+c$、$F_{n,b}=\sum_{j=0}^b\binom{n+j}{j}^2q^j$。考察 $F_{n-1,b-1}F_{n+1,b+1}-F_{n,b}^2$。通过表示每项系数都非负。$T(c)$ 为从此以后所有行都通过的最小行号。先前[公开补充稿第 302–310 行](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L302-L310)明确留下最优渐近常数和通过后持续性。此处讨论的是正内移与平方幂。孙智伟原题的对角截断、全幂次命题、向外截断和仅在 $q=1$ 处的数值比较，各有不同的量词。

1. [持续性主证明](inward_persistence/Proof_zh.md) 和英文稿第 2–4 节。最高次、低次、尾部下界、导数证书与小参数的逐行分类相结合。对 $b>T(c)$，非常数支撑系数严格正。$b=T(c)$ 允许某个非常数系数正好为零。
2. [两候选证明](inward_persistence/Sharp_zh.md) 与[系数定位算法](inward_persistence/Algorithm_zh.md)。$Y=Ac^2+Bc$，$A=29.32366939447802213\ldots$，$B=-4.42934974615489347\ldots$。所有内移量满足 $\lfloor Y-9/8\rfloor+1\le T(c)\le\lceil Y-3/10\rceil$。输入 $c\ge12$ 时只需检查至多两个高次系数，各需一次卷积求和。小参数另有 11 行验证表。计算中不得直接用截断的十进制常数取整。
3. [格点修正](inward_persistence/Lattice_zh.md) 与[超越性、分布和间隔](inward_persistence/Distribution_zh.md)。后一个附录补上前一个末尾的等分布步骤，也覆盖了末次失败与等差模式。二阶渐近式中的误差在取整号内。英文稿统一定理编号，早期分篇中文笔记使用各自的编号。

### 核对实例

| $c$ | 最小通过行 $T(c)$ | 较小候选行的被测缺次及符号 |
|---:|---:|---|
| 12 | 4,169 | 155 正，156 正 |
| 45 | 59,181 | 592 负，593 正 |
| 100 | 292,793 | 1320 正，1321 正 |
| 1,000 | 29,319,240 | 13232 负 |
| 100,000 | 293,236,251,010 | 1323503 负 |

缺次为 $r=2b-d$。例如 $c=45,b=59180$ 时，$d=117768,117767$ 的两项分别是 142193 位的负数和 142192 位的正数。[直接卷积](inward_persistence/raw45.py) 独立从二项式系数出发，输出首尾各 18 位和 SHA-256。哈希对象为一个 ASCII 正负号紧接绝对值的最短大端字节串。结果见 [raw45.txt](inward_persistence/raw45.txt)。

### 哪些结果是程序核验的

| 材料 | 实际覆盖范围 |
|---|---|
| [主记录](inward_persistence/replay.txt) | finite.py 在 $2\le n\le4096$ 和 $1\le c<\sqrt n$ 的 172704 行分类。infinite.py、sharp.py、lag_check.py 在有理数上计算多项式和各项误差。lattice.py 用向外舍入整数区间核对二阶常数。 |
| [交叉检查](inward_persistence/cross_check.py) | 原始卷积核对 3486 行所有支撑系数，另检查 504 个临界系数、1521 个矩值和 15 组 Bernstein 下界。部分多项式输入来自主证书。 |
| [样本](inward_persistence/last-2000.csv) | 前三列依次为内移量、最小通过行、上一行所有负项的缺次。最后一列为近似偏移，只供绘图。前 2000 项中有 339 次双负，相邻配对 13 次，间隔二和六各 0 次。长期理论密度为 $0.1679444728058878\ldots$，样本比例为 $0.1695$。 |
| [另一套样本核验](inward_persistence/audit_sample.py) 和 [输出](inward_persistence/audit_sample.txt) | 不导入原生成器。逐步向下舍入未平方的归一化项，误差随步数至多线性增长。用乘积差逐项控制卷积。每一行都核对最后失败行的负项。584 个通过行查系数，1416 个通过行由阈值上界直接确定。小参数尾部以有限差分枚举整数。该检查仍以正文的区间和定位定理为前提。 |

[技术复核笔记](inward_persistence/peer_check.md) 是前期 AI 复核，范围限于其中列出的持续性、锐界和算法。全参数证明以英文稿及其有限证书为准。极限分布和间隔结论使用另外的解析论证。

## 3　统计物理稿的证明结构

[Watanabe 猜想 1](https://arxiv.org/html/2612.02542v1#Thmmainconjecture1) 问每个覆盖与基图相比首零点如何。本文比较同一基图的全部连通 $d$ 层覆盖。只有全局第一名改变才算一次。允许基图含桥，限制平面性的是基图。层数上界 $D$ 预先固定，耦合变量 $u=\tanh\beta$ 的非退化紧区间位于 $(1-10^{-6}/D^3,1)$。指定的窗口共同适用于所有 $2\le d\le D$，不同层数的精确交点无须重合。

- 英文稿第 2–4 节把问题转成标记自旋多项式的最大根。相关性下界逐类排除其他连通覆盖。二阶差分把任意有限顺序编码为整数个双端单元。
- 第 5–6 节用平面大图和一个一致的一阶导数估计保持首根与交替次序。一般区间使用 [Watanabe 引理 11.2](https://arxiv.org/html/2612.02542v1#S11.Thmtheorem2)。第 7 节对较小区间给出不需要该外部引理的证明。
- 第 8 节给出同图二层及三层 $A\to B\to A\to C$ 的具体参数。边长参数 $L=2^{10^{195}}$。总顶点数为 $12L^2+1$ 加外部图顶点数。程序使用[整数计数表](unbounded_switches/ABAC.json) 与符号界，不生成该图。
- [有限检查记录](unbounded_switches/replay.txt) 覆盖 46232 个局部置换、四组小参数下的传递置换组、24 组完整多项式比较、简化环的 16 种接线及 3 张小基图上的 50 个连通覆盖。小图用于核验图的构造与局部双射，不能用它们代替显式大图的首零点证明。
- [近邻文献与检索边界](unbounded_switches/audit/literature.md) 列出可能重合的结果及其差别。相近结果有公开预印本、仓库证明、问题登记与摘要。各自的证据等级以笔记中的说明为准。

另有两份早期推导，分别讨论[多层推广](unbounded_switches/audit/general_d.md)与[统一外场](unbounded_switches/audit/reservoir.md)。参数范围、符号和定理表述以英文主稿为准。

## 4　排版及审读说明

两篇英文稿均包含完整 LaTeX 源和所需 PDF 矢量图。用 Tectonic 在相应文件夹编译，可将输出送往新的独立目录，例如在 inward_persistence 中执行 tectonic -X compile --outdir EXISTING_DIRECTORY inward-threshold.tex。物理稿的文件名为 optimal-covers.tex。首次使用排版器可能需要下载其软件包。公式复制到纯文本时个别大括号或可伸缩括号会随 PDF 解析器出现编码差异，精确公式以 LaTeX 源为准。

两篇论文各自的 figures.py 可重画图，运行它们会改写相应 PDF 图文件，建议另取副本。中文导读的源在 guide 文件夹。重建时从包根目录运行 python guide/build_guide.py EXISTING_DIRECTORY，保留两个论文目录和 guide 的相对位置。测试排版环境为 Typst Python 包 0.15.2、ReportLab 5.1.3、pypdf 7.4.0，字体含宋体、微软雅黑及 Typst 随附的数学字体。Windows 默认使用微软雅黑字体文件，也可设置 REPORT_CJK_FONT。换字体后请重查分页。重建文件的二进制哈希可能受字体、时间戳和软件版本影响。

论文及证明程序由 OpenAI Codex 辅助推导、编程、审阅和撰写。多路复查使用过部分相同输入。包内没有涵盖新结论的 Lean 形式化证明。公开仓库对先前命题的形式化范围不延伸至这些新稿。查阅的公开资料不能穷尽未收录或未发表工作。两个方向均需由外部研究者独立审读，尤其是从有限证书到无穷范围的推理，以及统一外场下所有竞争者的排除。
