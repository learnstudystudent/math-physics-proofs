# 二项式幂的逐行分类与有限铁磁图的零点估计

中文匿名研究记录，2026-12-16。公开复证与逐行分类，详见[许可说明](../NOTICE.md)。第三方依赖各自遵循上游条款。人工智能辅助编写，尚未经过同行评议。机器核验只检验给出的数学命题，无法鉴定谁最先取得结果。

**先读[研究方向审查](AUDIT.md)。** 孙智伟提出的上升二项式全称命题已有反例。普通三次幂与上升族整列分类也有在先公开稿。这里保留可核验证明、细化分类和独立物理笔记。公开核验记录可供读者重复计算，不能据此主张首证。

## 阅读顺序

| 方向 | 中文文稿与定理入口 | 所证明的范围 |
| --- | --- | --- |
| 普通二项式 | [7 页证明](reports/Franel_audited_zh.pdf) · [三次幂](franel/FranelInteger.lean) · [总定理](franel/OrdinaryClass.lean) | 任意非负整数指数、每一中心行与所有尾序列。三次幂的最早起点是 8 |
| 上升二项式 | [10 页证明](reports/Rising_rows_audited_zh.pdf) · [整列分类](rising/Classification.lean) · [首次失败](rising/RisingClass.lean) | 2、3 次幂整列成立。每个更高整数幂的首次失败行及其后所有行均获判定 |
| 有限铁磁伊辛图 | [9 页证明](reports/Ising_exact_zh.pdf) · [只用顶点数及阈值](ising/IsingFast.lean) · [三顶点最优界](ising/IsingThreeEnd.lean) | 有限图的根处导数与根间弦长估计、最优整数中心、三顶点模型的最小弦长与取等条件 |
| 复核过程和出处 | [参考文献与边界](SOURCES.md) · [检查记录](evidence/) · [文件校验值](SHA256SUMS.txt) | 55 个 Lean 模块，76 个导出目标。目标中包含等价写法、引理与算例，其数量不表示独立发现数 |

### 如何读两个下标

固定指数 m 后，每一行是一个多项式 P。中心 n 对应的差为 P(n−1) P(n+1) − P(n)²。要求逐个系数非负。整列从下标 s 起成立，意味着对每个中心 n>s 都成立。下面的两类都在 k=0 到 k=n 截断。

- 普通二项式的第 k 个系数为 C(n,k)^m。指数 0 没有一行通过，指数 1 差恒为零。指数 2 整列通过，仅 n=j=2 有内部零项。指数 3 通过的中心为 1 以及 9 起的全部整数。在中心 8 和 9，二次项分别为 −84 和 324。指数至少为 4 时仅中心 1 通过。
- 上升二项式的第 k 个系数为 C(n+k,k)^m。指数 0 和 1 在每个中心都失败，指数 2 和 3 在每个中心都通过。对其余指数，4、5、6、7 至 10、11 及以上这五组的首次失败中心分别是 23、7、5、4、3。在分界之前，从 1 到 2n 次均为严格正数。从分界开始二次项总是负数。
- 两份文稿对应孙智伟猜想 1.1(i) 的两句话。第一句成立且有公开先例。第二句关于所有 m≥2 的断言已有反例，本包复核已知的整列分类并给出逐行判定。猜想 1.1(ii) 所问的双重求和不在此证明范围内。

## 一条命令检查

在解压后的本目录执行。默认只用 Python 3.10 或更新版本的标准库，全程可离线运行。

~~~text
python -B verify_all.py
~~~

先校验 SHA-256，再依次重建数学证书、逐字比较生成的 Lean 代码、复算样例并检验小图。默认模式没有运行 Lean。可按需要增加下列选项，它们可以组合。`--terms` 已含 `--audit`，两者二选一。

| 命令 | 额外检查 | 需要事先备好 |
| --- | --- | --- |
| `python -B verify_all.py --symbolic` | SymPy 复算两套展开，主要正性算例扩至 200 行 | SymPy，本机 1.14.0 |
| `python -B verify_all.py --audit` | 读三份导出，查哈希、所有目标及基础公理 | Python 标准库 |
| `python -B verify_all.py --terms` | 对每一份导出完整运行六个程序 | Lean 4.36.0 的六个可执行程序在 PATH 中 |
| `python -B verify_all.py --rebuild` | 将三套 Lean 源码放进空目录逐模块重建并回放 | 配置好的 LEAN_PATH 或预备完毕的三个 Lake 目录 |

`evidence` 内的 `ordinary_build.log`、`rising_all_build.log`、`ising_exact_build.log` 记录编译器版本、单个模块的 SHA-256、重建、重放及目标。相应的 `*_sixchecks.log` 为导出对象的检查结果。报表是本机成功运行的记录。通过清单只能检验文件是否与打包时一致，无法认证作者身份。

## 单独运行一个项目

~~~text
python -B franel/franel_check.py
python -B franel/generate_franel.py --check
python -B franel/examples.py --rows 200 --symbolic
python -B rising/square_check.py
python -B rising/generate_signs.py --check
python -B rising/cubic_check.py
python -B rising/examples.py --rows 200 --symbolic
python -B rising/row_checks.py --rows 50 --powers 20
python -B ising/ising_check.py
python -B ising/exact_examples.py
python -B compare_rows.py
~~~

普通三次幂复算使用两条不同的代数路线。第一条直接展开远离中心的三变量多项式，第二条将它分解为五层和一个平方。Lean 用第二条路线。上升平方按加权次数分成齐次组，验证 26 次换元。另有 30 组有限检验共 574 个正系数，`RisingWindow.lean` 通过内核规约核实每一组。独立的 Python 整数卷积另查 54,600 个系数。上述数值实验不代替对全部指数与行号的证明。

物理程序用有理数指定边权。下例返回三角形的斜率下界 9/8、中心分母 2 和距离下界 9/16。其实际最小弦长为 3/2，见文稿第 6 和 8 页。用三顶点的专用命令会输出距离的平方。

~~~text
python -B ising/ising_check.py --n 3 --edge 0 1 1/2 --edge 1 2 1/2 --edge 2 0 1/2
python -B ising/exact_examples.py --three 1/2 1/2 1/2
python -B ising/exact_examples.py --three 1/2 1/2 1
python -B ising/exact_examples.py --fast 3 1/2
~~~

给定原图和 0 ≤ t < 1，只保留边权不超过 t 的边需仍然连通。此时 `--fast N t` 输出弦长下界 N / floor(N²/4) × ((1−t)/(1+t))^(N−1)。此命令只读两个数，连通性由调用者确保。对三个顶点，`--three a b c` 则使用三个顶点对的有效边权，各对的重边相乘，缺边取 1。若 σ=ab+bc+ca<3，最近两个零点的平方距离为 3−σ。在上述连通条件下，三个顶点允许的最小平方距离恰为 (1−t)(3+t)，取两条同权边组成的路径即可达到。

默认物理自检覆盖两端点、重边及自环、全部 64 张带标号四点简单图，动态规划与穷举比较 256 次，复变量包络检验 512 次。补充自检覆盖 729 组有理三元组、38 张连通四点简单图和 21 条路径。子集动态规划有 2^N 个状态，适合小图。零点的圆定理和严格连通情形的单根性有已知先例，文稿区分定量不等式、书面推论与有限算例。

## 证明对象与源码重建

`check_terms.py` 依次调用 `leanchecker`、`leanchecker-paranoid`、`con-ron`、`con-leche`、`nanoda_bin` 和 `lean4lean`。这些程序有部分共同实现，六次检查不等于六次独立的同行评议。三份对象各自只含 `propext`、`Classical.choice`、`Quot.sound` 三条标准基础公理。导出对象含用到的上游声明，直接重放不要求完整的 Mathlib 源码。

| 对象 | 未压缩字节 | 记录数 | 目标 |
| --- | ---: | ---: | ---: |
| `Ordinary_terms.zip` | 316930235 | 6393561 | 16 |
| `Sun_powers_terms.zip` | 317518170 | 6393202 | 21 |
| `Ising_terms.zip` | 59259854 | 1133433 | 39 |

每个目录均提供 `lean-toolchain`、`lakefile.toml`、`recheck.py`。固定使用 Lean 4.36.0 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本机使用已预备的本地依赖。如果在新环境首次安装依赖，进入每个项目分别执行以下命令。准备依赖需要网络，导出及核验本身无需网络。

~~~text
cd franel
lake update
lake exe cache get
lake env python -B recheck.py --export my_terms.ndjson
python -B check_terms.py --file my_terms.ndjson
~~~

将示例中的 `franel` 换成 `rising` 或 `ising` 可运行另两个项目。若环境已配置 LEAN_PATH，直接执行 `python -B recheck.py` 即可。`--export` 要求目标文件尚不存在。自己导出的文件用 `--file` 检查目标、公理和内核接受情况，不强求字节与打包版本完全相同。编译遇到警告、占位证明、意外公理或缺失回放时会退出失败。若只检查包内证明，可在项目内运行 `python -B check_terms.py`。

## 排版与授权

三份 PDF 内嵌中文和数学字体。`reports/build_pdf.py` 可重排全部文稿。本机使用 Python typst 0.15.2、reportlab 5.1.3、pypdf 7.4.0 及 Windows 中文字体。可运行 `python -B reports/build_pdf.py rebuilt`。非 Windows 环境可将 `REPORT_CJK_FONT` 设为可用的中文 TrueType 字体路径。字体变化可能导致重新分页。

包内不含 Lean 可执行文件、完整 Mathlib 或字体安装文件。第三方依赖的许可与版本见 [third-party](third-party/)。[早期上升族分类](background/Sun_powers_zh.pdf)和[有限图导数界](background/Ising_zeros_zh.pdf)保留了较短推导，所述旧模块数对应原版。当前验证以本目录的扩展版源码与清单为准。
