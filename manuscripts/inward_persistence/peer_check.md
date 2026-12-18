# 内移截断二项式平方的技术复核

**复核日期为 2026 年 12 月 16 日。** 本次由另一名 AI 代理审阅[持续性证明](Proof_zh.md)、[两候选阈值定理](Sharp_zh.md)、[两系数算法](Algorithm_zh.md)及其程序。未发现使定理 1–3 失效的反例或推理缺口。复核保留了主程序的多项式输入和部分工具。尚需外部同行评审。

## 容易影响结论的环节

1. 主证明第 2 节的卷积边界在 $a=0$ 时也成立。展开中心四次式，代入格点二阶、四阶矩，所得恰为 `finite.ptail`。第 3 节沿相同缺次比较相邻两行，次数相差 2。在 $n=4096$ 处，前后适用区间重合。跟踪的是 $nZ$ 的导数。首个通过行中可能取零的情形已被保留。
2. 主证明式 (11) 的伯努利数约定、格点平均和式 (15) 的齐次导数误差与 `infinite.py` 一致。锐界附录式 (A6) 另行处理指数余项，避免将固定误差直接除以趋零的 $e^2$。式 (A7) 在精确临界点消去低阶系数。程序在有理近似路径上删项，附录再以复圆盘上的 Cauchy 估计比较两条路径的 Taylor 余项。这两步都必须保留。
3. 两系数算法的附加界 $p_w\ge-2.93176586$ 已复算。扣除 $w$ 偏移造成的损失，区间外仍有 $0.0349e^2$ 的下界，超过式 (A6) 的误差。候选行和候选缺次都向外取整，边界相等时也能覆盖。以 $c=45$ 为例，较小候选 $b=59180$ 的 $r=592$ 项负、$r=593$ 项正。故 $T(45)=59181$。

## 可重放的交叉检查

在此目录运行下列命令。末行加 `--extended` 会做较大的整数乘除。

~~~text
python -B finite.py
python -B infinite.py
python -B sharp.py
python -B threshold.py --self-test
python -B cross_check.py --extended
~~~

有限部分重放了 172,704 行。另写的 [cross_check.py](cross_check.py) 从 $U,V$ 重新展开恒等式及临界展开中的 $F,P$，直接求和核对 0 至 76 次的偶数矩，共 1,521 个插值节点。对 15 个正负性或导数界，先将区间仿射映至单位区间，再利用 $t^k$ 的 Bernstein 系数 $\binom jk/\binom nk$ 转换。所得最小系数与主程序的精确分数全部一致。五条曲线另经嵌套 Horner 法逐项比对。

反例搜索从原始二项式整数直接卷积，核对 $2\le n\le84$ 的全部 3,486 行，另在 $1\le c\le21$ 的阈值及前后各一行抽取 504 个系数。扩展检查对 $c=12,17,45,64,100,149,150,175$ 的候选及前一行使用降阶乘公分母重新计算临界项，均相符。这部分抽查用于发现程序错误，任意参数的结论依赖正文论证。

## 公开记录与优先权

已核对公开补充稿 [b284eb41 的原始定义和已知界](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L27-L59)及[末节提出的问题](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/inward.tex#L302-L310)。该版本明确留下锐渐近常数和通过后持续性。主证明已修正原来指向负系数计算的末节行号。配套[主文](https://github.com/raqeraw1215/shifted-binomial-squares-lean/blob/b284eb41d03142cb77ed56135af13fd32318df48/paper/main.tex)研究向外移动。Z. He 的[平方和立方](https://doi.org/10.5281/zenodo.24807847)取对角截断，[幂和的普通对数凸性](https://doi.org/10.5281/zenodo.25033455)取 $q=1$，后两项依据公开摘要区分。

另查了 arXiv、OpenAlex、DataCite 所收 Zenodo 记录、GitHub 公开仓库及提交，用已公开题名和 inward truncations、shifted rising-binomial、coefficientwise log-convexity 等术语交叉检索。未定位到同时给出正内移量逐系数持续性与锐阈值的其他公开证明。检索存在收录和时间差，不能据此认定全球首证。该问题属于[孙智伟原稿](https://arxiv.org/abs/2505.02767v4)的后续方向，结论不涵盖原题中的全幂次断言。
