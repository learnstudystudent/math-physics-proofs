# 两篇匿名稿的公开先证评审

**核查日期　2026 年 12 月 16 日　|　公开研究记录　|　版本 1.0**

以两个问题作为判据。公开材料是否已证明与本稿相同的命题，或者其更强定理只需代入本稿参数就能推出结论？同时逐项核对较弱版本，以免把几个已有结论打包后误判为原创。

**判断**　旧的孙智伟对角三次幂已有明确在先稿。对本轮的正内移平方阈值与连通覆盖最优者交替，两项主结论均未检出同等强度的在先公开证明。数学稿的提问来源和新增结论分界最清楚。物理稿有较多邻近成果，尤其需要补引用和限定措辞。两篇仍需独立数学审稿。公开检索无法确立全球首证，也无法预测录用。

| 审查对象 | 找到的最接近结果 | 评审意见 |
|---|---|---|
| 旧稿，对角线上的三次幂 | 11 月 22 日已经能下载同一命题的证明稿。12 月 4 日另有同题预印本 | **已有先稿**。撤下首证定位，可另评独立证明的简短性或形式化价值 |
| 正内移平方的二次量级、端部检查局限 | 12 月 12 日仓库补充稿给出上下界、显式负系数及固定窗口反例 | **已公开**。留作前人结果和推导起点 |
| 正内移下通过后持续、锐常数及线性项 | 同一补充稿末节明确留下前两问 | **未检出先证**。持续性和锐常数可分别作为主要贡献候选 |
| 至多两候选行、少量系数判定、格点分布 | 找到固定次数、标量取值和不同截断的结果 | **未检出等价结论**。需保留小参数处理和量词 |
| 统一耦合下最优连通覆盖反复更换、指定顺序 | 有对子比较、另一张基图上的固定最优者、其他模型中的最优交替、高阶零点的轨迹控制 | **未检出全局交替的先证**。新意应落在比较对象、覆盖约束及同时实现 |
| 物理证明里的磁化率界、星形比较和交叉编码 | Watanabe 的相位界、Cao 与 Xiao 的更强界、Gordon 与 Jager 的树模型 | **已有直接或方法先例**。不宜单列为首创 |

## 一　正内移平方稿

### 1. 最接近的公开文献直接提出了同一个问题

记 C(a,j) 为二项式系数。固定正整数 c，令 n=b+c，定义

> F(n,b) = ∑<sub>j=0</sub><sup>b</sup> C(n+j,j)² q<sup>j</sup><br>
> D(n,b) = F(n−1,b−1) F(n+1,b+1) − F(n,b)²

一行通过是指 D 的每个系数都非负。T(c) 是从该行开始此后各行都通过的最小正整数。这里 b 是行号，n 比 b 大 c。误把 n 当作行号会改变线性项。

[Shi、Chen、Yu 主文，第 16–35 行](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/main.tex#L16-L35) 研究向外多保留项的情形 b=n+c，得到以 n 度量的精确阈值。该仓库的[正内移研究补充稿，第 27–57 行](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L27-L57) 与本稿用同一 F、D、b、c、T。最关键的[固定提交 b284eb41](https://github.com/raqeraw1215/shifted-binomial-squares-lean/commit/b284eb41d03142cb77ed56135af13fd32318df48) 记录时间为 12 月 12 日 04:51:07 UTC。

- 补充稿给出 c²+⌈c/2⌉ ≤ T(c) ≤ 128c²。对 c≥150 还证明 T(c)>29c²。
- 取 b=29c²，靠近两端的一大批系数非负，次数 2b−13c 的系数却为负。固定长度的两端测试不足以判定整行。
- [补充稿第 302–310 行](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L302-L310) 明确提出锐渐近常数和一旦通过能否持续两问。定义中的“最终通过”仍允许阈值以前有零星通过行。取最小的最终阈值并不能证明持续性。
- 仓库[第 326–333 行](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L326-L333) 说明自己的 Lean 和计算验证范围及 AI 参与情况。那些验证并未覆盖本机两项新增结论。补充稿也明确说明未经同行评审。

### 2. 对本稿逐条拆分

| 本稿的断言 | 检索结论及边界 |
|---|---|
| 对任意 c≥1，通过当且仅当 b≥T(c)。b>T(c) 时支撑内的非常数项严格为正 | 未找到排除早期孤立成功行的在先一般证明。阈值行仍允许零系数 |
| lim T(c)/c² = sup T(c)/c² = A，A≈29.323669394478。线性项 B≈−4.429349746155 | 未检出 A 的同值表达式或能直接代入的定理。旧下界 29 不能当作最优常数。小数仅用于辨识，实际取整需用有保证的区间 |
| Y=Ac²+Bc，⌊Y−9/8⌋+1 ≤ T(c) ≤ ⌈Y−3/10⌉ | 区间至多有两个整数。旧稿给出的区间随 c² 增长，不能决定相邻候选 |
| c≥12 时，在较小候选行至多检验两个随参数移动的系数。c≤11 另算 | 旧稿排除了固定长度的两端窗口。这一排除不涵盖随 c 变化的系数位置 |
| 末次失败行恰有 1 个或相邻 2 个负系数。A 超越，阈值中心化后有极限分布，双负比例约 0.16794447 | 未检出相同结果。等分布和超越性工具都有经典来源。新意只可指向其在本阈值上的应用及导出的具体规律 |
| 双负事件的间隔 2、6 不可能，长度不超过 5 与长度至少 6 的等差模式有不同判据 | 未检出同一集合上的先例。该结论依赖前面的格点分析，不能把它单独算成又一个外部猜想的解决 |

### 3. 旧三次幂与容易混淆的结果

[孙智伟原文，猜想 1.1(i)](https://arxiv.org/html/2505.02767v4#S1) 有几种不同的多项式。这里讨论第二个断言，指数 m≥2、上限 n、系数 C(n+j,j)ᵐ。取 m=4、n=23，直接展开差的二次项得 −2,999,950。这一个例子已经否定了对全部 m 的说法。对 m=3 的证明则有多份公开先稿。

| 公开记录 | 核对结果 |
|---|---|
| [11 月 22 日早版](https://doi.org/10.5281/zenodo.24437746) 与[同日更新](https://doi.org/10.5281/zenodo.24438493) | 已查看压缩包内两篇中文稿的命题，明确包括对角平方、三次幂和高次反例。早版本记录创建于 09:14:02 UTC。早于本机 12 月 15 日的旧稿归档 |
| [11 月 29 日 Takeyama](https://doi.org/10.5281/zenodo.24647198) 与[12 月 4 日 He](https://doi.org/10.5281/zenodo.24807847) | 前者讨论 m≥4 的反例。后者给出三次幂全部次数及平方的部分次数。两者均以各行自身指标截断 |
| [FlareZ123 的对角平方](https://github.com/FlareZ123/sniper/blob/fc8a2e2fea6da42e9cae130deee86bcefad2a650/problems/sun-binomial-q-log-convexity/im-results/r2-complete-agent22.md) 与[另一份立方证明](https://github.com/QNcm7Qef8A/sun-cubic-q-log-convexity) | 公开的同类证明声明，均属于 c=0。这里只核对命题并确认有公开稿，不以仓库文字替代证明审查 |
| [He 的数值对数凸性](https://doi.org/10.5281/zenodo.25033455) 与[12 月 15 日实指数加权结果](https://github.com/FlareZ123/sniper/blob/4ddccc45b304248c3ba313bb501f75590010c4d0/problems/sun-binomial-q-log-convexity/im-results/rising-critical-prefix-agent47.md#L1-L35) | 前者取 q=1，后者对 q≥2⁻ᵐ 做数值比较。后者的前缀从高次端计数，也不等价于删掉最高 c 项 |
| [Takeyama 固定次数渐近，第 78–88 行](https://github.com/sntntHb/hadamard-qlogconvex/blob/c5f8efed577ad52bba8a7bf296c0c28730af5d03/paper/main.tex#L78-L88) | 先固定次数 r 再令行号增长，余项可依赖 r。本稿控制靠近 2b、随 b 增长的次数，不能交换这两种量词 |
| [Chen 等关于平方系数的论文](https://arxiv.org/abs/0810.2247)、[MathOverflow 491762 对应的形式化](https://github.com/sontheo/mo-491762-lean)、[Apéry β 型多项式](https://doi.org/10.5281/zenodo.25029829) | 依次使用 C(n,j)²、双重和、另一种二项式乘积。题名中的 Sun 和 q-log-convexity 不能代替核对定义 |

**一个可复算的区分例。** c=1、b=24、n=25 时，只有第 38 次系数为负。记第 37 至 39 次系数依次为 x、y、z。直接整数卷积给出 x,z>0、4xz−y²>0。故 q³⁷(x+yq+zq²) 在 q>0 上严格为正，其余项都非负。即使对所有正实数 q 已知 D(q)>0，也不能推出这里的通过判据。完整系数见 [certificates.json](certificates.json)。这个例子检验两类命题的差别，不承担一般阈值证明。

**一种通用定理的代入检验。** [Gao、Liu、Wang，定理 1.3，第 5 页](https://arxiv.org/pdf/2611.29517#page=5) 的三角递推要求 γ<sub>b</sub> 非负且不减。若把 T<sub>b,j</sub>=C(b+c+j,j)² 直接写成

> T<sub>b+1,j</sub> = (a<sub>b</sub>+γ<sub>b</sub>j)T<sub>b,j</sub> + (d<sub>b</sub>−γ<sub>b</sub>(j−1))T<sub>b,j−1</sub>

则 j=0 强迫 a<sub>b</sub>=1，j=b+1 强迫 d<sub>b</sub>−bγ<sub>b</sub>=R<sub>b</sub>，其中 R<sub>b</sub>=[(2b+c+2)(2b+c+1)/((b+c+1)(b+1))]² → 16。再取 j=1 得 γ<sub>b</sub>=[2(b+c+1)+1−R<sub>b</sub>]/[(b+c+1)²+b]，其渐近为 2/b，最终为正且趋于零，违反不减条件。这里仅排除了直接代入，未排除更复杂的变换。

## 二　首个 Lee–Yang 零点与最优连通覆盖

### 1. 先固定比较对象

以 τ 表示最小正虚场零点，u=tanh β，所有边耦合相同，所有点场强相同。固定有限基图 G 及层数 d，在**所有连通 d 层覆盖**里选择 τ 最大者。按固定基图上的覆盖同构分类。稿件要求对任意预设有限 D、相邻字母不同的有限顺序和分离窗口，在足够低温的紧区间内构造同一张有限简单平面三正则基图，使 2≤d≤D 每个层数都出现要求的顺序。交替是横截的，临界处恰两类并列。不同 d 的临界位置可在同一窗口内不同。基图可以有桥，不要求覆盖图本身平面，也不主张一个图同时支持无穷层数。

| 在先结果 | 它实际比较什么 | 与稿件的距离 |
|---|---|---|
| [Watanabe，猜想 1](https://arxiv.org/html/2612.02542v1#Thmmainconjecture1) 及[推论 4.12](https://arxiv.org/html/2612.02542v1#S4.Thmtheorem12) | 覆盖和基图的首零。推论已经取全体连通二层覆盖的最大值来定义间隙 | 取最大值本身已有先例。界或间隙未指定哪个覆盖在何时取得最大值。本稿不解决一般覆盖猜想 |
| [例 13.5](https://arxiv.org/html/2612.02542v1#S13.Thmtheorem5) 和 [AFTD OP-2912](https://rainwangphy.github.io/aftd-platform/problems/#OP-2912) | 双边三角形上给定一张三层覆盖，考察交换两条接线的后果。问题库给出两张图在不同参数的顺序反转证据 | 固定接线的局部比较、固定两图的比较和全部候选者的最大值是三个问题。第三节给出直接复算 |
| [Lee-Yang-Werner，研究评审第一节](https://github.com/aon253286-design/Lee-Yang-Werner/blob/04ab73b50f00d1635d4afdc9ed947d9dcf93e755/Research-Review.md#L12-L28) | K₃,₄ 的连通三层覆盖。作者报告将 46,466 个编码归到 112 个轨道，验证 111 个结式，所有正耦合下同一最优轨道 | 最直接的全局优化先例。其等价允许基图左右两部顶点重排。单个轨道与固定基图上的单个覆盖类有差别。文中最优轨道不随耦合更换 |
| [Schubr](https://doi.org/10.5281/zenodo.24801403)、[Badalov 的 K₃,₄ 研究](https://doi.org/10.6084/m9.figshare.35214409.v2) 及[轮图研究](https://doi.org/10.6084/m9.figshare.35214406.v2) | 特定基图或耦合区域内与基图相比的首零 | 与“哪张覆盖的首零最晚”没有直接蕴涵关系 |
| [He 的温度反转](https://doi.org/10.5281/zenodo.25181048)、[Newton 的二层零点计数](https://doi.org/10.5281/zenodo.25167431)、[He 的钉扎相位](https://doi.org/10.5281/zenodo.25065618) | 比较基图阈值以前的零点个数，或相位余量 | 计数变化不提供候选覆盖之间的首零排序 |
| [FlareZ123 的星形扭转](https://github.com/FlareZ123/sniper/blob/01e5064701cceb6245c08dae2776adfd389fd773/problems/ising-cover-lee-yang-zeros/im-results/star-twist-all-zeros-agent39.md)、[研究汇总](https://github.com/FlareZ123/sniper/blob/b3309540db9e83b8577016eacb1f1bb8679957aa/problems/ising-cover-lee-yang-zeros/README.md#L1-L24) | 特定扭转族的多个零点、矩与累积量 | 扭转构造已有使用记录。尚未看到它控制其他所有接线并产生指定交替 |
| [Kang 的反例](https://doi.org/10.5281/zenodo.24810657)、[Cao 与 Xiao 的高阶零点轨迹，第 2 页定理 1.1、1.2](https://doi.org/10.5281/zenodo.25269660) | 当同一张图改变耦合时，第 2 个及以后的零点可以反复改变方向，甚至同时逼近曲线 | 与低温编码思路接近。这些定理明确从 j=2 起，用一张图的高阶零点，未给出全体覆盖中第 1 个零点的最大化者 |
| [单点和双点逆问题](https://doi.org/10.5281/zenodo.25269854)、[随机提升的累积量比较](https://doi.org/10.5281/zenodo.25270017)、[随机提升的边缘涨落](https://doi.org/10.5281/zenodo.25270058) | 使用非均匀场识别图，或讨论随机抽样下的典型行为 | 逆问题改变了观测场。高概率比较不能排除罕见的极值候选 |

### 2. 三处需要主动说明的方法渊源

**磁化率与首零界。** 稿件第 5.2 节已经引用 [Watanabe 引理 11.2](https://arxiv.org/html/2612.02542v1#S11.Thmtheorem2) 的相位导数界。标记自旋星形下界也已引自[引理 11.12、11.13](https://arxiv.org/html/2612.02542v1#S11.Thmtheorem12)。建议再引 [Xu Cao、Wenxuan Xiao，定理 1.1 和 4.2](https://doi.org/10.5281/zenodo.25156159)。令最大磁化率 χ=k+s，其中 k 为整数，0 ≤ s < 1。后文的上界 r₊ 由 kt+arctan(s tan t)=π/2 确定。arctan 在非负半轴上凹，故 arctan(s tan t)≥st。于是 τ≤r₊≤π/(2χ)≤π/(2χᵥ)。非整数 χ 时中间的界严格改善。这个比较只给各图的上界，无法仅由两个上界决定两图实际首零的次序。

**最优者多次更换。** [Gordon 与 Jager 的正式论文](https://doi.org/10.1002/net.20363) 在线时间为 2009 年 12 月 18 日，刊载于 2010 年 Networks 55 卷 181–186 页。[作者稿命题 2.1、2.5](https://webbox.lafayette.edu/~gordong/pubs/GordonJaeger.pdf#page=6) 给出树上最优根在两相邻顶点间按预设有理断点轮换。[定理 2.7](https://webbox.lafayette.edu/~gordong/pubs/GordonJaeger.pdf#page=8) 实现指定顶点的各种排列。树上根点可达的其他点数期望为 Σ p^dist，与零场铁磁 Ising 树在 p=tanh β 时的局部磁化率减一相同。这是数学上的直接联系。它没有比较不同覆盖的统一外场配分函数零点。

**网络交叉和结式。** [Kelmans](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1998/98-39.html) 已在可靠性函数中指定多处交叉及重数。[Kündgen 与 Patno，定理 3](https://arxiv.org/pdf/1705.06473#page=10) 构造最优通信协议的任意多个分段断点。独立边网络和 Ising 传递的并联公式不同。仅就两端关联而言，串联相乘，并联 a∥b=(a+b)/(1+ab)，可由固定两端自旋后相乘权重得到，参见 [Sokal 的串并联化简](https://arxiv.org/pdf/math/0503607)。由此直接算得

> (ac∥bd) − (ad∥bc) = (a−b)(c−d)/(1+abcd)。

以长 k 的链和两条并联的 k+1 链为例，差的符号由 1−2u+u^(2k+2) 决定。该函数在 (0,1) 内严格凸，在 1 处为零且导数正，另有唯一内部单根。不同 k 的内部根不同。反复使用上式可构造多个两两交叉。这个推论是本次评审用于判断方法距离的推导。它不涉及全体覆盖的最优性。另在本次新增的三层有限证明中，去除公共因子和用结式排除候选者的方法直接参考了上列 K₃,₄ 计算，已在短稿中标明。

## 三　复核 OP-2912 时得到的两个临界点

**此节是本轮补充工作。** 下列结论写在[单独的四页短稿](switch-note.pdf)中。其形成晚于本次审查所针对的两篇匿名稿。问题及极限猜测归公开问题库。对两张指定图的完整推导和三层全局分类，在本次可检索范围内均未找到已经公开的同等结论。

### 1. 登记记录问了什么

[AFTD 的 OP-2912](https://rainwangphy.github.io/aftd-platform/problems/#OP-2912) 按登记字段换算为 12 月 3 日 05:08:26 UTC。已复核[原打包前的 12 月 15 日快照](https://github.com/rainwangphy/aftd-platform/blob/498cfdb26781895238ad56353e8a641e43a99a9e/web/data/kb.json.gz)和[次日快照](https://github.com/rainwangphy/aftd-platform/blob/64d0033289a4ca46551763c00269efc615bdfcf9/web/data/kb.json.gz)，两条记录一致，标为 open。登记状态可能滞后于别处的论文，He 对其他题的工作就是一个提醒。全部检索以命题为准。

取有 N=3m 个顶点的环，每条边复制一次得到 H。取 L=3k，m≥3，1≤k≤⌊m/2⌋。从边 {0,1} 与 {L,L+1} 各取一条，改接为 {0,L+1} 与 {L,1}，得到 H′。设 q=exp(2J)>1。问题问两图首零是否只交叉一次，以及固定 k 时临界 q 除以 m 的极限。

### 2. 两张指定图只交叉一次

令 x=π/N，正数 Q 由下式确定。

> Q² = [cos x − sin x / sin(Lx)] / (1 − cos x)

当 q < Q 时 H′ 的首零更早，q=Q 时相等，q > Q 时 H′ 的首零更晚。穿越时两者导数之差非零。这个结果对 N≥8、2≤L≤⌊N/2⌋ 也成立。代入原题的 N、L 并让 m 增大，Q/m 趋于 √(18−6/k)/π。

**为何是首零。** 未改接环的首零 t₀ 满足 cos t₀ = √(1−q⁻⁴) cos(x/2)。按四个切口自旋展开，改接图在 t₀ 处的配分函数除以正因子后恰为 sin(Lx)(q²−Q²)/(q²+1)。负值保证之前已有零。正值本身不能排除更早的零。短稿进一步证明 q≥Q 时 t₀ < x，并由相反自旋配对得知配分函数在 (0,x) 严格递减，才得到第一正零的比较。完整计算在短稿第 1–2 页。

### 3. 全体连通三层覆盖的交替更早

取 m=3、k=1，基图为每边各有两条平行边的三角形。T 为仅让一条基边进行三循环、其他边维持层号的覆盖。首零越晚越好。对 6 条基边分别作此操作，在固定基图的等价关系下得到 6 个类。

| 参数范围 | 全部最优类 | 含义 |
|---|---|---|
| 1 < q < q★ | 仅 H | 双边九环胜出 |
| q=q★ | H 及 6 个 T 类 | 7 个最优类并列 |
| q > q★ | 6 个 T 类 | H 与 H′ 此后交换先后时，两者都无法最优 |

全局交替点 q★ 是 q⁶−3q⁴+1 在 q>1 的唯一实根。两张指定图之间的交叉点 Q 是 3q⁶−27q⁴−3q²+19 在 q>1 的唯一实根。两个严格区间分别为

> 1.6968751402421 < q★ < 1.6968751402422<br>
> 3.0055093692001 < Q < 3.0055093692002

在 25 个不同配分多项式中，按首零从晚到早排名。q=2 时 H 第 2、H′ 第 4，q=5 时 H 第 8、H′ 第 4。两个参数下 T 都是第 1。公开例子的两两交叉确实存在，拿它代替全局最优者交替会把临界点算错。

完整表格见[两个样本的排序及区间](certificates.json)和[全区间消元证书](all_couplings.json)。[主核验程序](check_all_couplings.py)只依赖标准库和[枚举模块](check_examples.py)。[独立复核程序](independent_sympy.py)使用 SymPy。另附[两图恒等式复核](check_switch.py)。

**可重复的证据。** 选定生成树并固定其层号后有 6⁴ 种接线，筛出 1,250 种连通接线。再按同时重标层号归为 235 个类，共 25 个不同配分多项式。主程序在整数上证明 23 个结式平移后同号，另单独处理 H 和 T 的共同线性因子与剩余交叉。独立程序更换生成树，用负自旋集合的内部边计数和二项式展开生成多项式，再用符号消元与 Sturm 根计数核对 50 个最大根区间及两个临界点。一项补充验证直接穷举 8 至 15 点的自旋，完成 36 个 Laurent 多项式恒等式和 108 次浮点抽查。后者只用于发现计算错误。

这给出一张有平行边的基图、一个层数、一次全局变化。原物理稿要求简单平面三正则基图、同一基图支持多个预先指定的层数、任意顺序和分离窗口。两项结论可独立阅读，有限例的正确性无法替代原稿的一般证明。

## 四　时间记录与可核查的检索范围

### 1. 时间怎样解释

[旧版本标识及 SHA-256](reviewed_versions.json) 标出最初两稿和 ZIP 的本机时间。原 ZIP 的最后修改时间为 2026 年 12 月 16 日 05:19:15 UTC，约为北京时间 13:19。该时间只帮助识别审查对象。私有存档、文件哈希、Git 提交时间和数据库创建时间均不足以单独证明公开先后。

| 12 月 16 日的 Zenodo 记录 | 创建时间，UTC，省略小数秒 | 审查处理 |
|---|---|---|
| [高阶零点的可指定运动](https://doi.org/10.5281/zenodo.25269660) | 05:18:23，记录修改于 05:22:54 | 与本机打包时间非常接近，公开生效时刻未知。列为同期工作 |
| [首零逆问题](https://doi.org/10.5281/zenodo.25269854) | 05:19:35 | 同期不同命题 |
| [随机提升的累积量比较](https://doi.org/10.5281/zenodo.25270017) | 05:23:57 | 同期不同命题 |
| [随机提升的共同随机位移](https://doi.org/10.5281/zenodo.25270058) | 05:24:53 | 同期不同命题 |

### 2. 检索台账

[查询式与重放链接](queries.csv) 记录了 57 个有结果响应的结构化查询，含零命中和分页请求。[原始题录索引](index_hits.csv) 将 2,974 条返回记录按链接忽略大小写合并为 2,449 个链接。同一论文的不同 DOI、版本及镜像仍会重复，宽关键词还会命中大量无关题录。**这些数字不能当作精读论文数或统计置信度。** 检索另包括中英文网页、GitHub 的仓库、文件和提交搜索，以及从主文参考文献向前追溯。这些途径没有混进以上计数。

| 来源 | 请求次数 | 返回条数，含重复 | 主要用途 |
|---|---:|---:|---|
| DataCite | 22 | 2,270 | 预印本和代码 DOI、关键词、标题、作者交叉检索，含同名作者噪声 |
| arXiv | 7 | 216 | 题名与摘要、不同术语、近月新增 |
| Zenodo | 9 | 64 | 记录和版本，部分另取原始附件 |
| Crossref | 6 | 285 | 按标题相关度取前 35 或 50 条，另查关键期刊 DOI |
| OpenAlex | 7 | 134 | 标题、两个起点的被引关系 |
| MathOverflow | 5 | 2 | 论坛标题和文本 |
| OpenReview | 1 | 3 | 补充查找 Lee–Yang 预印本 |

[存储库核查记录](deposits.json) 包含 23 个直接定位的 Zenodo 或 Figshare 记录，其中 21 个有至少一份用平台摘要值核对过的原始附件，共 22 份附件。记录中保留文件名、校验值、版本和链接。文件完整性校验只说明取得的文件与平台记录相符。另见 [19 项 GitHub 文件索引](github_files.json) 与 [OP-2912 快照校验](problem_snapshot.json)。

**检索路径。** 数学侧用作者、原问题编号、rising binomial、shifted、inward truncation、persistence、eventual cutoff、coefficientwise、q-log-convexity、Turán 等不同组合，并区分幂次、截断方向和常数。物理侧用首零与 principal zero、cover、lift、maximizer、extremal、switch、rewiring、doubled triangle、temperature reversal、reliability 和 optimal root 等英文表达及中文近义词。也查阅了 [OpenAI 数学仓库的固定版本目录](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md) 与公开 AI 研究资料。搜索返回的同编号材料以平台、作者、题名一起核对，例如 [Hexagon 索引中的同号条目](https://github.com/Galuisss/papers/blob/12c99b4376a375cdee55bc6a28309f033727e22a/further-contributions/README.md) 属于四维流形问题。

**盲区。** 未公开稿、内部报告、付费全文、隐藏分支、尚未被索引的新稿、用完全不同符号写成的等价定理均可能漏检。MathSciNet 的直接网页访问受限，未取得完整的专业引文数据库检索结果。Crossref 的宽检索按相关度截取，GitHub 的代码搜索也可能漏掉新仓库。因此不能承诺“全网无人先证”，也不提供无统计依据的原创概率。

## 五　建议怎样写入论文

**优先处理数学稿。** 保留最直接补充稿对两个问题的明确提法，主动写出 Θ(c²) 和固定端部测试失败的来源。建议摘要先说“通过的行恰好构成一个终段”，紧跟两行界。把二阶分布单列为进一步结论。正文补充对角线幂次工作的范围说明。稿内“常数为超越数”的证明仍宜交由熟悉 E 函数的评审独立复核。

**物理稿要把最强的量词放在一起。** 由同一有限简单平面三正则基图、全部连通覆盖的首零最大化、预先指定的有限层数范围和交替顺序共同界定贡献。补引 Gordon 与 Jager、Kündgen 与 Patno、Cao 与 Xiao 的磁化率界及同期高阶零点工作。强调温度范围、只要求窗内发生、不同层数临界值可不同。将三层计算放在独立短稿，避免混淆简单图和多重图的结论。

**可直接采用的英文定位。**

> The inward-truncation supplement established quadratic bounds for the eventual cutoff and asked whether a passing row can be followed by a failure. We address this persistence question and determine the leading and linear terms of the cutoff.

> Our result prescribes the sequence of maximizers of the first positive field zero over all connected covers of a fixed degree. One planar cubic base realizes the prescribed sequence for every degree in a given finite range. Earlier work on optimal roots, network reliability and higher Lee–Yang zeros provides related constructions for other observables.

以上两段均应在使用时保留本报告列出的对应引用。评审针对 12 月 16 日原稿。公开版补充了先例与引用，检索截止日期不变。
