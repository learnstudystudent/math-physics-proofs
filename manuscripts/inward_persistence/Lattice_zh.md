# 格点修正　从全域证书到阈值的二阶渐近式

**匿名研究稿 · 2026 年 12 月 16 日**

本节承接[全参数持续性证明](Proof_zh.md)与[两候选定理](Sharp_zh.md)。记 $T(c)$ 为首个逐系数非负的行号，$Y(c)=Ac^2+Bc$。所有极限均取正整数 $c\to\infty$。本节的[独立校核脚本](lattice.py)只用 Python 标准库，无需其他程序的计算结果。

## 1　结论与误差的精确含义

令 $d(x)=\min_{k\in\mathbb Z}|x-k|$。有常数 $\rho,\eta,v,v_2$，使得
$$
\boxed{\quad
T(c)=\left\lceil Ac^2+Bc+v-v_2 d(\rho c+\eta)^2+\xi_c\right\rceil,
\qquad |\xi_c|\le C/c .
\quad} \tag{L1}
$$
这里 $C$ 是独立于 $c$ 的常数。第 4 节给出各常数的精确定义。其前几位为
$$
\begin{aligned}
\rho&=13.235058743391714\ldots,&\quad
\eta&=-3.115166126757168\ldots,\\
v&=-0.349403984976209\ldots,&
v_2&=2.977174488962824\ldots .
\end{aligned}
$$
在 $b=T(c)-1$ 时，每个负系数的缺次都满足 $r=\rho c+O(1)$。式 (L1) 中的误差在取整符号内部，无法直接删去。某一行的连续临界值如果离整数很近，末位符号仍需精确判定。本节只讨论格点展开；关于分布需另证相应等分布条件。

## 2　临界格点的一致定位

沿用主证明的记号
$$
n=b+c,\quad e=n^{-1/2},\quad w=ce,\quad r=2b-d,\quad
s=re/2,\quad m=s+w,\quad y=ke-s,\quad 0\le k\le r.
$$
在高次区间 $0\le r\le b$，$Z$ 为主证明式 (4) 的正归一化，高次系数 $C_{2b-r}$ 与 $Z$ 同号。记
$$
H(s)=\int_0^1 \exp(s^2(1-u^2))\,du,\quad
h(s)=\sqrt{(1+H(s))/2},\quad
s_*=\operatorname*{argmin}_{s\ge0}(h(s)-s),\quad
\alpha=h(s_*)-s_*,\quad m_*=s_*+\alpha.
$$
两候选定理给出 $-9/8<T(c)-Y(c)<7/10$，故 $T(c)$ 与 $T(c)-1$ 均包含在 $b=Y(c)+u,\ |u|\le3$ 内。以下估计均在该固定区间一致。由 $A=\alpha^{-2},\ B=-1-2A\beta$，
$$
n=A(c-\beta)^2+u-A\beta^2,\qquad
w=\beta e+\alpha\sqrt{1-(u-A\beta^2)e^2}.
$$
这里 $c-\beta>0$，必须取正根。因此 $e\asymp 1/c$，且
$$
\delta:=w-\alpha=\beta e-\frac{\alpha}{2}(u-A\beta^2)e^2+O(e^4). \tag{L2}
$$

对充分大 $c$ 有 $w<0.1858$、$n\ge4096$。主证明引理 2 与两候选定理附录第 4.1 节说明，任何非正的非常数支撑系数只能位于 $1.16\le s\le1.255$。现在用已证的实变量不等式将区间缩到格点尺度。

令 $w_+=\alpha+\beta e+0.037e^2$、$s_+=s_*-1.17e$、$x=s-s_+$。由附录 (A6)、(A8)、(A9) 以及 $\widetilde p_w$ 在该紧集上有界可知
$$
Z\ \ge\ 2x^2-0.05e|x|-C_0 e^2.
$$
具体地，在 $w_+$ 处用 $\widetilde p_{ss}>4$ 进行二次下界估计，中心值大于 $0.004e^2$，中心斜率绝对值小于 $0.05e$。再用 (L2) 所给 $w-w_+=O(e^2)$ 及 (A6) 的格点余项即可。这里使用的是光滑比较函数 $\widetilde p$ 的导数。实际格点和不需要按 $s$ 连续延拓。

故 $Z\le0$ 蕴含 $|x|=O(e)$，亦即
$$
t:=\frac{s-s_*}{e}=\frac r2-s_*\sqrt n=O(1). \tag{L3}
$$
又 $\sqrt n=(c-\beta)/\alpha+O(1/c)$，从而
$$
\rho=\frac{2s_*}{\alpha},\qquad
t=\frac{r-\rho c}{2}+\frac{s_*\beta}{\alpha}+O(e).
\tag{L4}
$$
右端常数项的正号来自减去 $s_*\sqrt n$ 时的负负相消。式 (L3)、(L4) 证明了非正系数的定位。反过来，任一满足 $r-\rho c=O(1)$ 的整数 $r$ 都是合法缺次且有 $t=O(1)$，因为 $b\asymp c^2$。以下二阶展开对每个固定界 $|t|\le C_1$ 一致，包括稍后用到的最近整数。

## 3　局部卷积展开及端点系数

### 3.1　有理核、对数和权重

主证明式 (4)、(5) 给出 $Z=\langle VG\rangle$，尖括号代表 $r+1$ 个等距格点的算术平均。令 $B_0=s^2-y^2$。在 $s,w$ 的上述紧集上，所有分式的分母一致远离零。用有理式交叉相乘可得
$$
\begin{aligned}
G&=g_0+eg_1+e^2g_2+O(e^3),\\
g_0&=1-m^2+(2m^2-1)y^2,\\
g_1&=m\left(1-\frac32m^2+\left(6m^2-\frac{13}2\right)y^2+2y^4\right),\\
g_2&=\frac{-7m^4+9m^2-2}{4}
 +\frac{46m^4-78m^2+11}{4}y^2
 +\left(10m^2-\frac{11}{4}\right)y^4+\frac12y^6.
\end{aligned} \tag{L5}
$$

对数递推的展开为
$$
\log V=B_0+eL_1+e^2L_2+O(e^3),\qquad
L_1=\tfrac32mB_0,\quad
L_2=\tfrac14(7m^2-3)B_0+\tfrac7{24}(s^4-y^4).
\tag{L6}
$$
其直接检验方法是令 $y$ 改成 $y+e$ 后相减。使用 $\ell(x)=-\sum_{j\ge1}(1-2^{-j})(ex)^j/j$，与 $2(\ell(m+y)-\ell(m-y-e))$ 相比至 $e^3$ 完全相同，余项一致为 $O(e^4)$。起点 $y=-s$ 的对数严格等于零，累加至多 $2s/e$ 步即得 (L6)。

写 $E_y=\exp(B_0)$，令
$$
\phi_0=E_y g_0,\quad
\phi_1=E_y(g_1+L_1g_0),\quad
\phi_2=E_y\big(g_2+L_1g_1+(L_2+L_1^2/2)g_0\big).
$$
由 (L5)、(L6)，$VG=\phi_0+e\phi_1+e^2\phi_2+O(e^3)$。这些误差在每个格点上一致，平均不放大误差。

### 3.2　端点全权的修正

记 $\overline\phi=(2s)^{-1}\int_{-s}^s\phi(y)\,dy$。对每个 $\phi_i$，偶性给出
$$
e\sum_{k=0}^{r}\phi(ke-s)
=2s\overline\phi+e\phi(s)+\frac{e^2}{6}\phi'(s)+O(e^4).
$$
为看清正负号，在任一小区间 $[a,a+e]$ 将函数在中点展开。梯形值减积分等于 $e^2(\phi'(a+e)-\phi'(a))/12+O(e^5)$。四阶导数在上述紧集上一致有界，故逐区间相加后余项为 $O(e^4)$。导数差望远镜相消，偶性使两端导数之差为 $2\phi'(s)$。补全两端半权后，另得 $e\phi(s)$。

除以 $2s+e=e(r+1)$，依次比较系数得
$$
\begin{aligned}
Z&=F(s,w)+eP(s,w)+e^2 Q(s,w)+O(e^3),\\
F&=\overline{\phi_0},\\
P&=\overline{\phi_1}+\frac{\phi_0(s)-F}{2s},\\
Q&=\overline{\phi_2}+\frac{\phi_1(s)-P}{2s}+\frac{\phi_0'(s)}{12s}.
\end{aligned} \tag{L7}
$$
最后一项中 $\phi_0'$ 对 $y$ 求导，先固定 $s,w$ 再代入 $y=s$，故 $\phi_0'(s)=(\partial_y g_0-2yg_0)|_{y=s}$。式中 $-P/(2s)$ 来自分母的展开。$s$ 远离零，除法保持余项的一致性。

### 3.3　积分求值

分部积分给出
$$
M_0=H(s),\qquad
M_{2j}=\overline{E_y y^{2j}}
=\frac{(2j-1)M_{2j-2}-s^{2j-2}}2\qquad(j\ge1).
$$
因此
$$
\begin{aligned}
F&=(1+H)/2-m^2,\\
P&=H\left(\frac{3ms^2}{4}-\frac{3m}{8}-\frac1{4s}\right)
-\frac32m^3+m^2s-ms^2+\frac{11m}{8}-\frac s2+\frac1{4s},\\
192s^2 Q
&=H\big(108m^2s^6+60m^2s^4-3m^2s^2-72ms^3
 +36ms+28s^6-72s^4-21s^2+24\big)\\
&\quad-336m^4s^2+576m^3s^3-570m^2s^4+435m^2s^2\\
&\quad+192ms^5-528ms^3-36ms-48s^6+134s^4-91s^2-24 .
\end{aligned} \tag{L8}
$$
这里 $m=s+w$，$H=H(s)$。对以 $s,m,H$ 表示的表达式，固定 $w$ 求 $s$ 导数要用
$$
\partial_s\big|_w=\partial_s\big|_{m,H}+\partial_m+
\left((2s-1/s)H+1/s\right)\partial_H,\qquad
\partial_w\big|_s=\partial_m.
$$
因此不能只对 (L8) 中显式的 $s$ 次幂求导。

## 4　配方与极小格点的中心

星号表示 $s=s_*, w=\alpha$。令
$$
\begin{aligned}
K&=F_{ss}^*/2=H''(s_*)/4-1,\qquad
\beta=P^*/(2m_*),\\
J&=P_s^*-2\beta,\qquad D=Q^*+\beta P_w^*-\beta^2,\qquad
\lambda=\alpha m_*.
\end{aligned}
$$
$F^*=F_s^*=0$，$F_w^*=-2m_*$，$F_{sw}=F_{ww}=-2$。$K>0$ 可由 $h''(s_*)>0$ 及 $h'(s_*)=1$ 得到，也由有理区间独立验证。代入 $s-s_*=te$，对 (L7) 展开，
$$
\begin{aligned}
Z
&=-2m_*\delta+Kt^2e^2-2te\delta-\delta^2\\
&\qquad+e\big(P^*+P_s^*te+P_w^*\delta\big)+e^2Q^*+O(e^3).
\end{aligned}
$$
由 (L2) 一次项为 $e(P^*-2m_*\beta)=0$，二次项给出
$$
Z/e^2=Kt^2+Jt+D+\lambda(u-A\beta^2)+O(e).
$$
定义
$$
\boxed{\quad
v=A\beta^2-\frac{D-J^2/(4K)}{\lambda},\qquad
v_2=\frac{K}{4\lambda},\qquad
\eta=-\frac{2s_*\beta}{\alpha}-\frac JK .
\quad} \tag{L9}
$$
由 (L4)，$t+J/(2K)=(r-\rho c-\eta)/2+O(e)$。对有界 $t$ 配方后得到
$$
\frac{Z}{\lambda e^2}
=b-Y(c)-v+v_2(r-\rho c-\eta)^2+O(1/c).
\tag{L10}
$$
因此格点惩罚在 $Z$ 一侧取正号，在临界行号一侧取负号。这里 $v_2>0$。

## 5　用相邻两行严格推出取整式

令 $X_c=Y(c)+v-v_2 d(\rho c+\eta)^2$。由第 2 节，末次失败行 $b=T(c)-1$ 的任一负系数均在 (L10) 的有效范围中。由于 $(r-\rho c-\eta)^2\ge d(\rho c+\eta)^2$，选该负系数得
$$
T(c)-1<X_c+C_2/c.
$$
在首个通过行 $b=T(c)$，选取距 $\rho c+\eta$ 最近的整数 $r$，若并列任取一个。这个 $r$ 合法，且满足 (L10) 的有效范围。该行全系数非负，即
$$
T(c)\ge X_c-C_2/c.
$$
两式中的常数可统一取两者较大者。于是闭区间 $[X_c-C_2/c,X_c+C_2/c]$ 与半开区间 $(T(c)-1,T(c)]$ 相交。任取交点 $X_c+\xi_c$，便有 $|\xi_c|\le C_2/c$ 且 $\lceil X_c+\xi_c\rceil=T(c)$。这证明 (L1)，并允许首个通过行有零系数的情形。对有限多个较小的 $c$，增大常数即可令同式成立。$\square$

**直接推论。** 因 $d(x)^2\le1/4$，
$$
v-v_2/4
\le \liminf_{c\to\infty}(T(c)-Y(c))
\le \limsup_{c\to\infty}(T(c)-Y(c))
\le v+1 .
$$
仅凭此处的局部展开不能把两端不等号升级为等号。还需要对 $\rho c+\eta$ 与连续行号的小数部分作联合逼近。

## 6　独立有理数复算

执行

```text
python -B lattice.py
```

脚本用有理数稀疏多项式重建 (L5) 至 (L10)。对合并分母后的对称核，逐项检查从零次到六次；对数权重检查从零次到三次的差分。随后按分部积分递推求偶矩，对端点公式乘回 $2s+e$，核验二次项。程序自动按固定 $w$ 的链式法则求导，并在独立符号变量下检查常数位移、格点位移和完全平方恒等式。

数值部分所有区间采用分母 $10^{82}$ 的整数端点，每次乘、除、平方根向外取整。由 $H=\sum_{j\ge0}a_j$，其中 $a_0=1,\ a_j/a_{j-1}=2s^2/(2j+1)$，截至 100 次后以 $a_{100}q/(1-q)$ 控制余项，$q=2s^2/203$。再以 $H'/(4h)-1$ 的严格符号作 175 步二分，从 $[1,3/2]$ 包围唯一根 $s_*$。下表端点按 20 位小数向外舍入，脚本输出 32 位。

|常数|下界|上界|
|---|---:|---:|
|$\rho$|13.23505874339171418732|13.23505874339171418733|
|$\eta$|−3.11516612675716855725|−3.11516612675716855724|
|$v$|−0.34940398497620948504|−0.34940398497620948503|
|$v_2$|2.97717448896282445524|2.97717448896282445525|
|$v-v_2/4$|−1.09369760721691559885|−1.09369760721691559884|
|$v+1$|0.65059601502379051496|0.65059601502379051497|

这些数值不参与渐近等号的替换。解析余项、配方后的极小值比较及半开区间的取整逻辑均在正文给出。脚本核验有限有理运算，并非证明助手的全形式化。
