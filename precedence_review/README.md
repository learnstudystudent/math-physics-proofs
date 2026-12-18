# 先证评审与两个临界点的复算包

2026 年 12 月 16 日　·　公开研究记录　·　检索截止日期未变

先读 [9 页中文评审](review_zh.pdf) 或 [适合手机和桌面阅读的网页](review_zh.html)。网页可在断网状态打开，外部文献需点击后联网访问。[评审文字稿](review_zh.md) 可编辑。结论为一次公开资料检索的结果。不能由查无相同先稿推出全球首证。

## 补充研究

- [4 页英文短稿](switch-note.pdf) 与 [TeX 源码](switch-note.tex) 记录复核 AFTD OP-2912 时推导的两图交叉公式和连通三层覆盖的全部最优类。短稿第 1 至 2 页的解析证明不依赖有限计算。第 3 至 4 页的全局分类用到了精确有限证书。两项结果均待外部同行审阅。
- 此短稿是本次评审的附加工作。原两稿没有这两个新定理。它们不证明一般 Watanabe 猜想，不能代替原两稿的一般论证，也不等于解决了著名的物理学大猜想。
- 证明短稿的编译工作使用 Tectonic。无外部图形和参考文献文件依赖。重新编译时建议另拷贝源文件到临时目录，原目录内的 PDF 在校验清单中。
- [两篇研究稿](../manuscripts/README.md)的公开版已补充文献。评审记录保留当时的检索范围。这里不分发外部作者全文或外部仓库副本。

## 离线复算

解压后在本目录运行下列命令。第一条只需 Python 3.10 或以上，第二条增加独立 SymPy 复核。本次测试版本为 Python 3.12.7 与 SymPy 1.14.0。程序不联网、不安装依赖、不执行证据索引里的链接，也不要求使用任何私人仓库。

~~~text
python -B verify.py
python -B verify.py --sympy
~~~

- [check_examples.py](check_examples.py) 用整数卷积检查对角四次幂反例和 c=1、b=24 的标量正例，再在 q=2,5 对所有接线分类。[certificates.json](certificates.json) 保留两组完整最大根区间和名次。排序按不同多项式计。
- [check_all_couplings.py](check_all_couplings.py) 对余下每张竞争图计算结式。用整数行列式及有限差分做次数有界的精确插值。每个关键式的次数和点数均写在源码内。[all_couplings.json](all_couplings.json) 保存按 q=2 排列的谱、代表、分类数、区间与 23 组平移系数。T 指单边三循环类，H 指双边九环，H_prime 指交换两个切口后的一张图。x=cos²t 越小，第一正零越晚。
- [independent_sympy.py](independent_sympy.py) 用另一棵生成树、负自旋集合计数、二项式展开、符号结式与 Sturm 根计数验证上述记录。该程序不导入主程序。
- [check_switch.py](check_switch.py) 用直接自旋枚举检验切口恒等式，并在解析首零处进行浮点诊断。[switch_checks.json](switch_checks.json) 存样本和误差。浮点结果只作诊断，解析证明见短稿第 2 页。
- [SHA256SUMS](SHA256SUMS) 验证包内列出文件的完整性。即使全部检查通过，也只能验证指定代码覆盖的有限步骤与文件一致性。文献优先性、连续性定理和解析推理仍需阅读。

## 证据文件

| 文件 | 用途 |
|---|---|
| [queries.csv](queries.csv) | 57 个结构化查询的参数、响应条数、再次查询的 URL 和原响应哈希。动态索引会更新，重查结果可能不同。时间字段为此次保存到本机的 UTC 修改时间 |
| [index_hits.csv](index_hits.csv) | 按链接合并的题录。含同文不同版本、无关题录和同名作者。可按 query_ids 追溯。不同来源的年份、发表日、版本日口径不完全一致 |
| [coverage.json](coverage.json) | 结构化检索的分项合计。网页全文、GitHub 和手查的文献另行列示 |
| [deposits.json](deposits.json) | 版本 DOI、平台记录日期、原始文件摘要与下载地址。matched_files 为空表示只保留元数据 |
| [github_files.json](github_files.json) | 重点 GitHub 文件及 blob SHA。部分链接为默认分支，后续有可能更新，关键先例都另附固定提交 |
| [branch_scope.json](branch_scope.json) | 对 FlareZ123/sniper 补做的分支名检索。5,500 个返回名称中筛出 8 个，2 个无领先提交，6 个的改动涉及其他问题，包括删除二项式核的交错尾和、判别式及图多项式。没有逐文件查遍 5,500 个分支 |
| [problem_snapshot.json](problem_snapshot.json) | OP-2912 固定版本、解码后问题陈述的 SHA-256 及快照位置。取 gzip 解压所得 JSON 的 literature 列表中 ref 等于 OP-2912 的对象。无需运行外部程序 |
| [reviewed_versions.json](reviewed_versions.json) | 本次评审的原两篇 LaTeX 及两份旧 ZIP 的哈希和时间。文件时间无独立公开优先权效力 |

本轮中文评审和新增短稿均由 OpenAI Codex 协助形成，包含推导、检索、写作和程序验证。独立复算采用了另一种算法，未经过外部期刊审稿。引用外部结果时请查阅相应原件。
