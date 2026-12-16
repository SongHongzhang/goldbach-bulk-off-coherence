# 441 · 两份各自独立均匀且可以交换的符号

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightVeery.lean)

[440](440-height-pipit.md) 第二份符号由第一份按条件均值翻转。这里让两边地位完全相同。对一个标准正态向量施加带独立噪声的线性变换，在两端分别取符号。关键在于变换系数的选择，以及先扣除取符号函数中的线性部分。

## 1. 变换

沿用 440 的 $`P,I,a,c,H,h`$，令 $`u=|\mathfrak M_n|\ll H^4/n`$。以下论证也适用于任一实对称矩阵 $`0\le Q\le P`$。设

```math
 \alpha=\sqrt{2/\pi},\quad t=\pi/2,\quad
 R=1-tQ,\qquad S=(1-R^2)^{1/2}.
```

因 $`0\le Q\le1`$ 且 $`t<2`$，正半定平方根存在。取两个独立标准正态向量 $`g,b`$，设

```math
 g'=Rg+Sb,\qquad x_i=\mathrm{sgn}(g_i),\quad y_i=\mathrm{sgn}(g'_i).
```

$`g'`$ 的协方差为单位阵，互协方差为对称的 $`R`$，所以两份符号各自独立均匀，交换后联合分布不变。$`S^2\le2tQ`$，$`Q^2\le Q`$。故 $`S,Q`$ 的每一行欧氏范数都为 $`O(\sqrt u)`$，而 $`|Q_{ij}|\le u`$ 由正半定性给出。

## 2. 同一坐标的贡献

令 $`l(z)=\mathrm{sgn}(z)-\alpha z`$。对标准正态 $`G`$，$`\mathbb E|G|=\alpha`$，故 $`l(G)`$ 与 $`G`$ 正交，方差 $`1-\alpha^2`$。若另一标准正态 $`G'`$ 与它联合正态，相关为 $`r`$，则

```math
 \mathbb E\,l(G)l(G')=\alpha^2(\arcsin r-r).
```

这是 [440 第 3 节](440-height-pipit.md) 的角度公式及 $`\mathbb E(G'\mid G)=rG`$。因此 $`l(g')-l(g)`$ 的协方差矩阵 $`D`$，在非对角位置为 $`-2\alpha^2(\arcsin R_{ij}-R_{ij})=O(u^3)`$。在对角位置必须另算，得

```math
 D_{ii}=2(1-\alpha^2)-2\alpha^2(\arcsin R_{ii}-R_{ii})
 =2\alpha^2(\arccos R_{ii}-(1-R_{ii}))\ll\sqrt u.
```

最后一步用 $`1-R_{ii}=tQ_{ii}`$。逐行绝对和与 $`2|v_iv_j|\le v_i^2+v_j^2`$ 给出，对任意固定向量 $`v`$，

```math
 \mathbb E\big(\langle v,l(g')-l(g)\rangle^2\big)
 \ll (\sqrt u+n u^3)\|v\|^2. \qquad (1)
```

## 3. 取两次符号

第一次是逐坐标从正态变成符号。第二次是判断两组乘积谁大，见 [440 第 2 节](440-height-pipit.md)。取单位向量 $`A=a/\|a\|,C=c/\|c\|`$。令

```math
 X=\langle A,x\rangle,\quad Y=\langle C,y\rangle,\qquad
 Y_0=\langle C,l(g)\rangle+\alpha\langle RC,g\rangle+\alpha\langle SC,b\rangle .
```

由 (1)，$`\mathbb E(Y-Y_0)^2\ll\sqrt u+nu^3`$。$`X,Y_0`$ 均值为零，方差均为一，且

```math
 \mathbb E XY_0=(1-\alpha^2)\langle A,C\rangle+\alpha^2\langle A,RC\rangle
 =\langle A,(1-Q)C\rangle. \qquad (2)
```

这个等式说明为什么对 $`Q`$ 要乘 $`\pi/2`$。若直接取 $`1-Q`$ 作正态互协方差，扣掉的主弧项会少一个因子。

将 $`(X,Y_0)`$ 写为各坐标上独立向量之和，坐标内用 $`l(g_i),g_i,b_i`$ 三个变量。它们有界的三阶绝对矩足够，不要求坐标内独立。系数的平方和有界，单个系数至多

```math
 O(\|A\|_\infty+\|C\|_\infty+\sqrt u)=O(H^2/\sqrt n).
```

用同协方差的正态向量逐项替换，按 440 的平滑证明，宽度 $`s=H^{-3}`$ 时三阶余项为 $`O(s^{-3}H^2/\sqrt n)`$，边界代价为 $`O(s)`$。再由 (1)，将 $`Y_0`$ 换回 $`Y`$ 的额外代价至多 $`O(s+(\sqrt u+nu^3)/s^2)`$。于是

```math
 \boxed{\mathbb P(XY>0)=\frac12+
 \frac1\pi\arcsin\langle A,(1-Q)C\rangle+O(H^{-3}).} \qquad (3)
```

所有误差对上述 $`Q`$ 一致。平局也已包含在边界代价里。

取 $`Q=P`$，由 [440 式 (1)](440-height-pipit.md)，$`\|a\|\|c\|=nH+O(n)`$，$`|J|\ll nh`$，故

```math
 \pi H\big(\mathbb P(XY>0)-1/2\big)=J(n)/n+O(1/H+h^3/H^2).
```

仍须证明 440 式 (3) 的同向概率下界，这次用上面的对称分布。交换对称只给出两个方向的等价，不能直接给出下界。

下一步令 $`Q=1-\sqrt{1-P}`$，从共同的一份**符号**出发独立运行两次这个随机变换，检查是否能保留 (2) 的目标并使所有相同测试函数的相关非负。这里需重新抽取给定符号的正态振幅，不能把共同的正态向量当作共同的符号。

Lean 核验二阶变换、谱的标量不等式、协方差计算及任意有限对称矩阵的行和界。正态向量构造、反三角函数、平滑估计与渐近结论为纸面推导。
