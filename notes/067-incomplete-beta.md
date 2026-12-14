# 067 · 截断卷积里可以删去高虚部零点

2026-12-14 · [题面](../README.md) · [前一篇](066-conductor-gap.md) · [Lean](../lean/IncompleteBeta.lean)

[066 式 (2)](066-conductor-gap.md) 保留了频率区间 $`[-Q,Q]`$。零点的高度上限远大于 $`Q`$，直接延长积分后按绝对值估尾会损失高度。本篇先在实变量上卷积，用一个加了正实数的分母处理两个虚部的共同振荡。

## 1. 完整公式

沿用 066 的符号，特别是同一个 $`Q`$、素数和 $`S`$ 和辅助弧 $`\mathcal M`$。把零点表限制到

```math
 |\Im\rho_i|\le h^{24},\qquad h=\log\log n .
```

仍保留极点，所得指标集记为 $`\mathcal I_0`$。对极点取 $`s_i=1`$，对零点取 $`s_i=-1`$。对每个偶数 $`n/2\le m\le3n`$，

```math
 \begin{aligned}
 &\frac1m\int_{\mathcal M} S(\alpha)^2e(-m\alpha)\,d\alpha\\[3pt]
 &=\sum_{i,j\in\mathcal I_0}s_i s_j\,
 \mathcal K_m(\chi_i,\chi_j)
 \mathrm B(\rho_i,\rho_j)m^{\rho_i+\rho_j-2}
 +O_\epsilon(h^{-6}).
 \end{aligned}
 \qquad (1)
```

这里 $`\mathcal K_m`$ 是 [065 式 (1)](065-unit-average.md) 的完整算术系数，$`\mathrm B`$ 是普通 Beta 函数。参数 $`\epsilon`$ 只影响 066 的固定幂及隐常数。下面给出纸面证明。

## 2. 一个对所有子区间都成立的估计

记 $`p=\sigma+i\gamma`$、$`q=\sigma'+i\gamma'`$，其中 $`9/10\le\sigma,\sigma'\le1`$，令 $`\Gamma=\max(|\gamma|,|\gamma'|)`$。对任意 $`0\le a\le b\le1`$，

```math
 \left|\int_a^b z^{p-1}(1-z)^{q-1}\,dz\right|
 \ll(1+\Gamma)^{-1/3}.
 \qquad (2)
```

记被积函数为 $`g(z)`$。它的 $`L^2(0,1)`$ 范数一致有界，因为平方绝对值至多为 $`[z(1-z)]^{-1/5}`$。因此只需处理 $`\Gamma\ge1`$，且可以先取内点作为端点，再取极限。

置 $`R=\Gamma^{1/3}`$，令

```math
 \begin{aligned}
 F(z)&=z^p(1-z)^q,\qquad G(z)=p-(p+q)z+2R,\\[3pt]
 D(z)&=\Im G(z)=\gamma-(\gamma+\gamma')z .
 \end{aligned}
```

由于 $`\Re G\ge2R-1\ge R`$，有

```math
 \int_0^1\frac{dz}{|G(z)|^2}
 \le\int_0^1\frac{dz}{R^2+D(z)^2}
 \ll\frac1{\Gamma R}.
 \qquad (3)
```

若 $`|\gamma+\gamma'|\ge\Gamma/2`$，换元 $`u=D(z)/R`$ 并用反正切积分，右侧积分至多 $`2\pi/(\Gamma R)`$。否则 $`D`$ 在至少一个端点的绝对值为 $`\Gamma`$，全段变化量小于 $`\Gamma/2`$，积分至多 $`4/\Gamma^2`$。

现在 $`F'=(G-2R)g`$，故

```math
 \int_a^b g(z)\,dz
 =\left[\frac F G\right]_a^b
 +2R\int_a^b\frac{g(z)}{G(z)}\,dz
 -(p+q)\int_a^b\frac{F(z)}{G(z)^2}\,dz.
 \qquad (4)
```

用 $`|F|\le1`$ 和 (3)，对中间一项用 Cauchy 不等式。三项的绝对值之和为

```math
 \ll \frac1R+\frac R{\sqrt{\Gamma R}}+\frac{\Gamma}{\Gamma R}
 \ll \Gamma^{-1/3}.
```

这就得到了 (2)。正实数 $`2R`$ 保证分母处处可用，包括 $`D(z)=0`$ 的位置。

## 3. 先卷积，再处理频率截断

记 $`t=m/n`$，把 066 的 $`J_{ij}(t)`$ 写成 $`J_{p,q}(t)`$。取 $`0< u\le6`$，将两个区间 $`(0,3)`$ 上的幂函数在和为 $`u`$ 处卷积。换元 $`x=uz`$ 得

```math
 C(u)=u^{p+q-1}
 \int_{\max(0,1-3/u)}^{\min(1,3/u)}
 z^{p-1}(1-z)^{q-1}\,dz .
```

区间外取零。由 (2)，$`\|C\|_\infty\ll(1+\Gamma)^{-1/3}`$。在 $`0< u\le3`$ 时积分正好是 $`\mathrm B(p,q)`$。有限频率范围内直接交换积分顺序，得

```math
 J_{p,q}(t)=\int_0^6 C(u)
 \frac{\sin(2\pi Q(u-t))}{\pi(u-t)}\,du .
```

在 $`u=t`$ 处取极限。核的绝对值至多为 $`\min(2Q,1/(\pi|u-t|))`$，在这里的积分为 $`O(\log(2Q))`$。因此若 $`\Gamma>Q^{1/4}`$，则

```math
 |J_{p,q}(t)|\ll Q^{-1/12}\log(2Q).
 \qquad (5)
```

对 $`\Gamma\le Q^{1/4}`$ 改用频率侧补尾。若 $`|v|\ge1`$，对 $`I_p(v)=\int_0^3 x^{p-1}e(vx)\,dx`$ 在 $`1/|v|`$ 处分段，前段绝对估计，后段对指数分部积分，得

```math
 |I_p(v)|\ll(1+\Gamma)|v|^{-9/10}.
```

其中后段的幂函数导数在 $`(0,1]`$ 上至多为 $`(1+\Gamma)x^{-11/10}`$，在 $`[1,3]`$ 上为 $`O(1+\Gamma)`$。对 $`q`$ 同理。卷积连续且其傅里叶变换可积，故对 $`1/2\le t\le3`$ 用傅里叶反演有

```math
 \begin{aligned}
 J_{p,q}(t)&=C(t)+O\big((1+\Gamma)^2Q^{-4/5}\big)\\[3pt]
 &=t^{p+q-1}\mathrm B(p,q)+O(Q^{-3/10}).
 \end{aligned}
 \qquad (6)
```

特别地，$`h^{24}<\Gamma\le Q^{1/4}`$ 时，(2) 和 (6) 合用给出 $`J_{p,q}(t)\ll h^{-8}`$。

## 4. 汇总

066 的零点满足实部至少 $`9/10`$，对充分大 $`n`$ 成立。由 (5)、(6)，可以删去任一端虚部绝对值超过 $`h^{24}`$ 的配对，其余全部改用完整卷积，每对在 $`J`$ 上的误差一致为 $`O(h^{-8})`$。由 065、066，

```math
 \sup_{i,j}|\mathcal K_m(\chi_i,\chi_j)|\ll h,
 \qquad \sum_i|a_i|\ll1.
```

所以新误差合计 $`O(h^{-7})`$。由 $`a_i=s_i n^{\rho_i-1}`$ 及

```math
 \frac nm n^{p+q-2}(m/n)^{p+q-1}=m^{p+q-2}
```

即得 (1)，其中 $`O_\epsilon(h^{-6})`$ 来自 066。

## 5. 核验范围

[IncompleteBeta.lean](../lean/IncompleteBeta.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/IncompleteBeta.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.IncompleteBeta.weight_deriv | 复幂乘积的导数 |
| BOC.IncompleteBeta.denom_ne | 分母在闭区间上非零 |
| BOC.IncompleteBeta.quotient_deriv | 带平移的商的导数 |
| BOC.IncompleteBeta.smooth | 内部闭区间上的积分恒等式 (4) |
| BOC.IncompleteBeta.denom_sq | (3) 所用的分母平方下界 |
| BOC.IncompleteBeta.poisson | 斜率非零时任意区间的反正切积分上界 |

端点极限、范数估计、卷积反演和 (1) 的合并为纸面推导。下一步在移位平均上估计这些低虚部零点的贡献，并保留中心的符号。冻结命题未证。
