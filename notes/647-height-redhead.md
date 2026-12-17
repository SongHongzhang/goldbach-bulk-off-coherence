# 647 · 用一处二阶旋转合并全部真标记，费用直接读出缺口正部

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightRedhead.lean)

[645](645-height-scoter.md) 只让同一素处的两层合并。现在先把对数权转成切换次数，统一放在素数五。所得矩阵中没有大素数系数，矩阵自身和参照都不需要预知反射配对总数。

## 1. 一次左端选择

取 [642](642-height-courser.md) 未加例外修正的零一右表 $`j`$、置换 $`\rho`$，群阶 $`d=8X`$。按 [627](627-height-snowcock.md) 记 $`B(x)=\log A(x)=\sum_p(\log p)F_p(x)\le H_0`$。独立取零一数 $`b_x`$，均值 $`B(x)/H_0`$。定义

```math
 c_x(n)=(1-j(n-x))b_x+j(n-x)b_{\rho x},\quad
 a_n=\sum_x c_x(n),\quad b_*=\sum_x b_x .
```

存在同一选择对全部实际中心给出

```math
 H_0^2(a_n-b_*)=\sum_p(\log p)d_p^W(n)+O(XH^4/\sqrt z). \qquad (1)
```

确实，把 $`c_x-b_x`$ 写成 $`(b_{\rho x}-b_x)j(n-x)`$。取期望再换元，乘 $`H_0`$ 后得到 640 两层 $`Z_{pa}`$ 合并后的对数加权和。再乘 $`H_0`$ 用 642 第 1 节。固定右表后，每个 $`b_x`$ 对差的系数是两位之差，绝对值至多一。有界差取偏差 $`X^{3/4}`$，可对全部中心取并，费用吸收在 (1) 中。

## 2. 把预算装进参照

用 [428](428-height-skua.md) 的两种块

```math
 I=5I_2,\qquad R=\begin{pmatrix}3&-4\\ 4&3\end{pmatrix}.
```

以 $`c_x=0,1`$ 分别取 $`I,R`$，另补各 $`d`$ 块，得 $`6d`$ 阶 $`M_n`$，满足 $`M_n^{\mathsf T}M_n=25 I_{6d}`$。取

```math
 s_n=\left\lfloor \frac n{H_0^2}
 (\mathfrak S(n)-a_0(n)+1/2304)+1/2\right\rfloor,\qquad
 r_n=d+b_*-s_n .
```

因 $`|s_n|\ll Xh/H_0^2=o(d)`$，有 $`0\le r_n\le3d`$。参照 $`D_n`$ 前 $`r_n`$ 块取 $`\mathrm{diag}(1,25)`$，其余取 $`I`$。旋转块的 Smith 指数是 $`0,2`$，另一种是 $`1,1`$，故 [646](646-height-mallard.md) 的整数阈值只有一处有差异，

```math
 \boxed{\begin{aligned}
 C(M_n,D_n)/\log5&=(r_n-d-a_n)_+,\\ \frac{H_0^2 C(M_n,D_n)}{n\log5}
 &=\left(-J(n)/n-1/2304\right)_++o(1).
 \end{aligned}} \qquad (2)
```

第二式用 (1) 和 642 的积分关系。这是一次反射后取全部标记**总差**的负部。若逐中心把左边压至 $`1/4608`$ 以下，就能推出冻结下界。

## 3. 最优分解也能保持小块

按块置换尽量同类配对。记 $`S=\mathrm{diag}(1,25)`$。以下两个左式都等于 $`S`$：

```math
 \begin{pmatrix}-1&1\\ -4&3\end{pmatrix}
 R\begin{pmatrix}1&-7\\ 0&1\end{pmatrix},\qquad
 \begin{pmatrix}1&0\\ 5&-1\end{pmatrix}
 \begin{pmatrix}5&1\\ 0&5\end{pmatrix}
 \begin{pmatrix}0&1\\ 1&-5\end{pmatrix}.
```

外侧矩阵均幺模。实际旋转多出时，在未切参照的相应位置取第二式中间的三角块就能免费变换。参照旋转多出时，左乘 $`\mathrm{diag}(5,1/5)`$ 将 $`S`$ 变为 $`I`$，每块恰付 $`\log5`$。故系数与分母都可绝对有界。此处找最优配对仍需比较两侧数量。

**下一步。** 把 $`M_n,D_n`$ 同时取张量幂，允许混合全部新坐标的上三角参照。检验最大亏损是否仍在中间阈值，以及随幂次增长如何缩放。

Lean 核两项矩阵乘积、Gram 阵、换元代数、预算和正部扰动。集中、一般分解与积分为纸面。
