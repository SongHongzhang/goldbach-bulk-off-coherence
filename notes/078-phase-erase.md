# 078 · 保留指定相位，精确消去其余频率

2026-12-14 · [题面](../README.md) · [Lean](../lean/PhaseErase.lean)

[077](077-parity-laplace.md) 的正权平均会压低高虚部项。这里改在对数尺度上选有限个点。目标相位可保持在最不利的方向，离它的整数倍足够远的频率则可以全部消去。

## 1. 把变化留在相位里

沿用 077 的参数和 $`D,S,M,C`$。令 $`L=H/h^3`$，取 $`X=n e^v`$，其中 $`|v|\le L`$。在 077 第 2 节的数列上考虑 $`J(m)/m+C`$ 的平均。它等于

```math
 A(v)+O(k/h),\qquad
 A(v)=C+S-M+\Re\sum_{\omega}c_\omega e^{i\omega v}.
 \qquad (1)
```

对基准 $`n`$ 表中导子整除 $`D`$ 的非主特征，令 $`r,s`$ 分别遍历 $`\chi,\bar\chi`$ 的零点，按重数取有序对。按相同的实频率合并

```math
 c_\omega=S\sum_{\Im(r+s)=\omega}
 \chi(-1)\mathrm B(r,s)n^{r+s-2}.
```

共轭给出 $`c_{-\omega}=\overline{c_\omega}`$。极点已计入常数。频率为零的项单独保留，缺项取零。

验证 (1) 时，$`\log X=H(1+O(h^{-3}))`$，仍有 $`D\le (2\lfloor X/2\rfloor)^\delta`$。实部边界的 $`H(1-\Re r)`$ 变为 $`14k+O(k/h^3)`$，高度边界仍至少为 $`h^{24}/2`$。所以 077 的对称差估计仍适用。两个分母上限相差 $`O(H^2/h^3)`$，按同一导数界和新增项估计，代价 $`O(h^{-2})`$。去掉幅度因子 $`\exp(v\Re(r+s-2))`$ 的相对误差至多 $`O(k/h^3)`$，乘上 $`S\ll h`$ 和有界的绝对权和仍够用。此处没有对相位作近似。

## 2. 正权消去

指定 $`\Omega>0`$，取 $`P=2\pi/\Omega`$，在 $`[-P/2,P/2]`$ 内选 $`v_0`$ 使 $`c_\Omega e^{i\Omega v_0}=-|c_\Omega|`$。从其余正频率中选集合 $`I`$，要求

```math
 d_\omega=\mathrm{dist}(\omega/\Omega,\mathbb Z)>0,
 \qquad j_\omega=\left\lceil\frac1{4d_\omega}\right\rceil,
 \qquad P\left(\frac12+\sum_{\omega\in I}j_\omega\right)\le L.
 \qquad (2)
```

对每个所选频率，$`1/4\le j_\omega d_\omega\le3/4`$，故 $`w=\exp(i\omega P j_\omega)`$ 的实部 $`r`$ 非正。给位移 $`0,Pj_\omega,-Pj_\omega`$ 分别赋权

```math
 a=\frac{-r}{1-r},\qquad b=b'=\frac1{2(1-r)}.
```

三者非负、和为一，且 $`a+bw+b'\bar w=0`$。从 $`v_0`$ 出发独立叠加这些位移。(2) 保证所有点都在窗口内。目标相位不变，每个所选频率的平均乘子有一个因子为零，其余乘子模长至多为一。

因而冻结命题成立必有

```math
 2|c_\Omega|\le C+S-M+c_0
 +2\sum_{\substack{\omega>0,\ \omega\ne\Omega\\\omega\notin I}}
 |c_\omega|+O(k/h).
 \qquad (3)
```

若超过右侧连同误差，至少一个支持点对应的数列里存在实际违反点。这里的精确消去只对 (1) 的有限三角和成立。

由 $`j_\omega\le 3/(4d_\omega)`$ 和 [066](066-conductor-gap.md) 的表长，取 $`\epsilon\le1`$，至多有 $`O(h^2)`$ 个频率。因此当 $`\Omega\ge h^6/H`$ 时，可以同时删掉所有与 $`\Omega\mathbb Z`$ 距离至少为 $`h^6/H`$ 的频率，总长度为 $`O(H/h^4)`$。该选择不要求不同干扰频率相互分离。

## 3. 一对零点的符号检查

若非主部分只有奇实特征的一对简单零点 $`r=\beta+i\gamma,\bar r`$，其中 $`\gamma>0`$，取 $`\Omega=2\gamma`$。在半周期不超过窗口半径时，(3) 化为

```math
 2S n^{2\beta-2}
 \left(|\mathrm B(r,r)|+\mathrm B(r,\bar r)\right)
 \le C+S-M+O(k/h).
```

这里 $`\mathrm B(r,\bar r)=|\Gamma(r)|^2/\Gamma(2\beta)>0`$。同号虚部的两项能同时取到最负值，异号的两项本就为负。该例只演示判据，没有断言实际存在这样的表。

## 4. 核验范围

Lean 4.36.0 与 [009](009-marks.md) 的 Mathlib，严格通过，仅标准三公理。

| 定理 | 内容 |
| --- | --- |
| BOC.PhaseErase.erase | 给定非正实部，构造三点概率并消去该复数与其共轭的加权贡献 |
| BOC.PhaseErase.product_zero | 有限乘积中相应因子为零 |
| BOC.PhaseErase.mix | 三点加权平均至少为其中最小值 |

尺度窗口、相位选择和 (3) 属于纸面推导。仍需控制近共振项和逐点弧外项，冻结命题未证。
