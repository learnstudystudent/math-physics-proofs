# 复算记录与额外交叉检查

本目录配合相邻的 `research_screen` 目录使用。主证明、引用出处和正常运行方式见[主说明](../research_screen/README.md)。如只想核对某一项，所有命令均可在两目录的共同上级运行。

## 主证明包

- 早期筛选包的 SHA-256 为 `06feac1130e89695e03b66c20839fc65fa5095c3bc96d6e47cf5c7b1dabcdc6c`。此值标识原复算的输入。公开版调整了文稿、页脚和说明，当前文件以相邻目录的 SHA256SUMS 为准。
- [完整原始日志](full_replay.txt) 记录所选阶段及运行时间。复算使用 64 位 Python 3.12.7、SymPy 1.14.0。实际命令为 `python -B research_screen/verify.py --full --workers 11`，其中工作进程上限可按机器配置减小。运行环境为 Windows。实际运行时工作目录是新解压的 research_screen，命令行中脚本名为 `verify.py`，两种写法等效。
- 程序按阶段对照随包记录。日志中两次 `phase_exclusion` 分别从边子集和自旋计数出发，后一次带 `--audit`。两套程序共享待检参数与部分基础模块。它们不构成同行评议。
- [来源与范围](../research_screen/SOURCES.md) 列出已有相似结果与查新限制。主包按 SHA-256 固定版本，附录不会被其默认验证器调用。

## 附加的两种检查

1. [匹配多项式递推](matching_recurrence.py) 只需标准库。运行 `python -B research_screen_audit/matching_recurrence.py`。逐个删除顶点，以它未匹配或与某一邻点配对为互斥分支。独立构造匹配多项式后，使用有理数 Sturm 序列计数实根。读取报告中的候选接线和端点，核对 54 个首根与 27 个比值常数。这个测试针对常数本身，最优性须结合论文的全区间比较。[输出](matching_recurrence.txt)。
2. [高精度数值交叉检查](independent_asymptotic.py) 使用 mpmath 1.3.0。运行 `python -B research_screen_audit/independent_asymptotic.py`。从未展开的二项式表达式用 Gamma 函数延拓后做数值积分和对称差分，核对 16 个常数。[输出](asymptotic_crosscheck.txt)。本项用于发现计算差异，不能保证舍入误差上界，不能代替严格余项证明。严格常数的有理包围另见 [check_constants.py](../research_screen/check_constants.py)。

附加程序未导入主包内的证明模块。第二项是数值诊断，两项均没有把正文中的全部解析推理转成机器形式化证明。
