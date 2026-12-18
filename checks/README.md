# 公开版复算记录

下表列出 2026 年 12 月 18 日在本地运行的命令。工作目录为仓库根目录，Python 3.12.7、SymPy 1.14.0、mpmath 1.3.0、NetworkX 3.3。形式化部分使用 Lean 4.36.0 及 [Mathlib 固定版本](../formal/franel/lakefile.toml)。日志保留计算时的测量时间，复算耗时因机器而异。

| 输入与检查 | 本次结果 | 对应日志 |
|---|---|---|
| python -B formal/verify_all.py --symbolic --rebuild | 从三个项目的源码分别重建和回放 17、20、18 个 Lean 模块，核对 16、21、39 个目标 | [源代码回放](formal-source.txt) |
| python -B formal/franel/check_terms.py | 普通族证明对象，六种检查器退出码均为 0 | [普通二项式](franel-terms.txt) |
| python -B formal/rising/check_terms.py | 上升族证明对象，六种检查器退出码均为 0 | [上升二项式](rising-terms.txt) |
| python -B formal/ising/check_terms.py | 有限铁磁图证明对象，六种检查器退出码均为 0 | [有限图](ising-terms.txt) |
| python -B research_screen/verify.py --full --workers 9 | 重算有限图枚举、接线排除和五个交点的检查，重算早期渐近分析的有限步骤 | [全量计算](census.txt) |
| python -B research_screen_audit/matching_recurrence.py | 54 个匹配多项式根与 27 个比值常数 | [递推与有理区间](matching.txt) |
| python -B research_screen_audit/independent_asymptotic.py | 16 个高精度数值与所列区间一致，供诊断 | [数值复核](asymptotic.txt) |
| python -B manuscripts/verify_package.py --full --sample --serial | 九项阈值检查、两项未缩放整数卷积、2,000 行样本重建与复核、局部模型与小图构造 | [两份主稿](manuscripts.txt) |
| python -B precedence_review/verify.py --sympy | 核对 235 类覆盖、25 个多项式、50 个最大根区间及结式 | [双重边环](doubled-cycle.txt) |
| python -B row_1000_audit/check_limit.py | 符号化简与极限常数的数值复算 | [主常数](limit.txt) |
| python -B row_1000_audit/verify_rows.py | 直接核对内移量 1,000 的两个相邻行 | [整行判号](adjacent-rows.txt) |

## 如何解读

- [根目录的复算器](../verify.py)把这些命令分成标准库、完整 Python、Lean 回放和 Lean 重建几组。可按需组合参数。完整 Python 检查会生成临时表格。运行时应使用原版源文件，不要开启 Python 优化。
- 55 个模块和 76 个目标包含引理及等价写法，不能按数量宣称独立发现。上升族包含[三次幂专库的核心文件](https://github.com/learnstudystudent/sun-cubic-proof/tree/050ce59cb551907f23497a89f965c1996d327cdc/proof)。两个仓库的部分目标重叠。
- 三份导出的目标、依赖与公理由程序核对。六种检查器有部分共同实现。全部通过仍不能保证自然语言题意与形式化命题完全相同。核对时请先读定理签名与代码里的定义。
- 一般阈值和最优覆盖两篇稿件，以及双重边环的解析推导，都需要人工审读。枚举、符号和整数检查只覆盖程序明确实现的环节。论文的优先权和真伪不能单凭校验和或运行记录判断。
- [原始构建证据](../formal/evidence/)、[早期分类复算](../research_screen_audit/README.md)和[文献证据台账](../precedence_review/README.md)另行保留。文献检索截止于 12 月 16 日。
