# 157 · 两个平方与反向伸缩

2026-12-14 · [题面](../README.md) · [Lean](../lean/SkewPair.lean)

[156](156-three-heat.md) 的三个指数平方会放大误差。改用两个实窗，第二个窗由第一个窗向两个方向伸缩后相减得到。这同时解决整数层的选择和同高项的消去。假设 Dirichlet GRH，沿用 156 的 $`v,H,h,t_v,D`$。

## 1. 只在需要的地方取值

取 $`m=\lceil 100h\rceil`$。令 $`U`$ 为一个在 $`[-1/64,1/64]`$ 上的均匀变量与 $`m`$ 个在 $`[-1/(64m),1/(64m)]`$ 上的均匀变量之和，各项独立。定义

```math
 p(x)=\Pr(1/2+U\ge x),\qquad
 q_B(x)=p(x/B)-B p(Bx),\quad 9/4\le B\le5/2.
```

有 $`p(x)+p(1-x)=1`$，在 $`x\le15/32`$ 上 $`p=1`$，在 $`x\ge17/32`$ 上 $`p=0`$。对所有允许的 $`B`$，

```math
 q_B(y)=1\quad(15/32\le y\le1),\qquad
 q_B(y)=0\quad(y\ge85/64).
```

确实，第一个区间内 $`y/B\le4/9`$ 且 $`By\ge135/128`$。若 $`x+y=1`$ 且 $`x,y>0`$，只要 $`p(x)\ne0`$ 就有 $`q_B(y)=1`$。若 $`x+y\ge2`$，则 $`p(x)q_B(y)=0`$，因为 $`17/32+85/64<2`$。于是对任意正整数 $`k=x+y`$，

```math
 p(x)q_B(y)+q_B(x)p(y)=\mathbf1_{k=1}.\qquad (1)
```

对单个 $`B`$，这个核的正象限积分是 $`(B-1)/2`$，因为 $`\int_0^\infty p=1/2`$。为使积分等于 $`t_v`$，置

```math
 c=6-8t_v,\qquad q=cq_{9/4}+(1-c)q_{5/2}.
```

系数一致有界，且 (1) 依然成立。允许 $`q`$ 变号。

## 2. 同一高度上的相位

在 $`\Re s>0`$ 写 Mellin 变换

```math
 P(s)=\int_0^\infty p(x)x^{s-1}\,dx
 =\frac{\mathbb E(1/2+U)^s}s,\qquad
 Q_B(s)=(B^s-B^{1-s})P(s).
```

当 $`s=1/2+\mathrm i\gamma`$ 时，第二式的乘子是 $`\mathrm i r_B(\gamma)`$，其中 $`r_B(\gamma)=2\sqrt B\sin(\gamma\log B)`$ 为实数。写 $`r=c r_{9/4}+(1-c)r_{5/2}`$。对每条模 $`v`$ 的特征，取诱导本原特征的非平凡零点，按重数计。令

```math
 z_\gamma=v^{\mathrm i\gamma}P(1/2+\mathrm i\gamma),\qquad
 U_\chi=\sum_{|\gamma|\le Ch}z_\gamma,\qquad
 V_\chi=\mathrm i\sum_{|\gamma|\le Ch}r(\gamma)z_\gamma .
```

下文 $`C`$ 是足够大的绝对常数。定义

```math
 Z(v)=\frac1{2\varphi(v)}
 \sum_{\substack{\chi\bmod v\\d_\chi\ge v e^{-D}}}\chi(-1)
 \left(|U_\chi+V_\chi|^2-|U_\chi-V_\chi|^2\right).
```

展开每个括号并除以 2，$`z_\gamma\overline{z_\eta}`$ 的系数恰为 $`\mathrm i(r(\gamma)-r(\eta))`$。故所有同高项精确消失，系数还满足 $`O(\min(1,|\gamma-\eta|))`$。单个带实系数的模平方无法实现非零且逐项消去对角线的 Hermitian 型，因为它的每个对角元都是同一个系数乘上相应权的模平方。

## 3. 截高与公式

在 $`1/10\le\sigma\le2`$，先对宽的均匀变量积分一次，再依次积掉其余变量，得到

```math
 |P(\sigma+\mathrm i t)|\ll\frac1{(1+|t|)^2}
       \min\left(1,\left(\frac{C_0m}{1+|t|}\right)^m\right).
```

每次对半宽 $`d`$ 的变量求平均，在两个端点取幂次增一的差，分母多出 $`2d(s+j)`$，其中 $`j`$ 从 1 开始。底数始终在 $`[15/32,17/32]`$ 内，$`|s+j|\gg 1+|t|`$。第一步后直接估计也可，所以两种界同时成立。伸缩乘子在此竖带有界。

按 [150 第 3 节](150-scale-gap.md) 移线。设 $`S_\chi(f)=v^{-1/2}\sum_{l\ge1}\Lambda(l)\chi(l)f(l/v)`$，则

```math
 S_\chi(p)=\mathbf1_{d_\chi=1}\sqrt v/2-U_\chi+O(H^{-90}),\qquad
 S_\chi(q)=\mathbf1_{d_\chi=1}\sqrt v\, t_v-V_\chi+O(H^{-90}).
```

这里 $`\int q=t_v`$。换成本原特征花 $`O(H^2/\sqrt v)`$。两窗在零附近有界，移线仅到正实部，左侧竖线贡献 $`O(v^{-2/5}H)`$。由每单位高度计数，单端绝对权和 $`O(H)`$。取 $`C`$ 使 $`|t|\ge Ch`$ 时括号内的比值至多 $`1/4`$，则尾和 $`O(H4^{-m})`$。

把两式代入

```math
 \frac1{\varphi(v)}\sum_{\chi\bmod v}\chi(-1)
             2\Re\big(S_\chi(p)\overline{S_\chi(q)}\big).
```

由 (1) 和正交性，上式等于 156 的 $`B_1(v)`$。极点乘积给出 $`T(v)`$，极点交叉项为 $`O(H\sqrt v/\varphi(v))`$。沿用 156 的导子比例 $`H^{-50+o(1)}`$，单条代价仅为 $`O(H^2)`$。故

```math
 \boxed{\displaystyle R_w(v)/n-T(v)=Z(v)+O(H^{-40}).}
```

若只取一个 $`q_B`$，将公式中的 $`T(v)`$ 换为 $`v(B-1)/(2\varphi(v))`$ 即可。因此在整个伸缩区间，符号和随 $`B`$ 的斜率已知到函数值误差 $`O(H^{-40})`$，未知的是截距。由 [139](139-local-root.md)，仍需例如 $`(1-\tau)Z(n)-AZ\ge-1/1152`$ 这样的逐偶数下界。

[SkewPair.lean](../lean/SkewPair.lean) 按 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.SkewPair.flat、vanish、single、layer、empty 核验 (1) 的支撑和层选择，pole 核验插值，signed、diagonal、rankOne 核验极化、同高消去与单个平方的限制。Mellin 公式、截高和渐近结论均为纸面。原题未证。
