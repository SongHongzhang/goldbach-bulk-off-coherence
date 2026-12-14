# 069 · 短区间内任意偶余类的平均与导子整除条件

2026-12-14 · [题面](../README.md) · [前一篇](068-conductor-blocks.md) · [Lean](../lean/ProgressionProjection.lean)

[068](068-conductor-blocks.md) 按导子与中心的最大公因数分组。这里再加一个可选择的整数 $`D`$。沿一步为 $`D`$ 的等差数列平均，主项中留下的正好是导子整除 $`D`$ 的那部分零点表。弧外项可以直接借等比和估计，允许 $`D`$ 达到辅助弧上限。

## 1. 选定余类和区间

沿用 [066](066-conductor-gap.md)、[067](067-incomplete-beta.md) 的 $`n,H,h,k,Q,\mathcal I_0`$ 以及极点和零点的符号 $`s_i`$。取

```math
 \begin{gathered}
 2\le D\le Q,\quad 2\mid D,\quad 2\mid t,\\[3pt]
 [x,x+y]\subseteq[n,2n],\qquad
 nH^4/Q\le y\le n/H^2.
 \end{gathered}
```

令 $`\mathcal A`$ 为该区间内所有 $`m\equiv t\pmod D`$ 的整数。对 $`q_0=\lfloor\log_2(n+2)\rfloor^2`$，置

```math
 \begin{aligned}
 C_D(q_0;t)&=\sum_{\substack{q\mid D\\q\le q_0}}
 \frac{\mu(q)^2 c_q(t)}{\varphi(q)^2}T(q_0/q),\\[3pt]
 \mathfrak S_D(t)&=\prod_{p\mid D}
 \left(1+\frac{c_p(t)}{(p-1)^2}\right).
 \end{aligned}
```

这里 $`T`$ 为 [060](060-progression-tail.md) 中的平方 sinc 积分。对 $`d_i,d_j\mid D`$，沿用 [065](065-unit-average.md) 的允许单位类 $`\Omega_D(t)`$，定义

```math
 B_D(i,j;t)=
 \frac1{|\Omega_D(t)|}
 \sum_{u\in\Omega_D(t)}
 \overline{\chi_i(u)\chi_j(t-u)}.
```

因 $`D,t`$ 都是偶数，允许类非空。令

```math
 \begin{aligned}
 F_D(x;t)&=\Re\sum_{\substack{i,j\in\mathcal I_0\\d_i\mid D,\ d_j\mid D}}
 s_i s_j B_D(i,j;t)\,
 \mathrm B(\rho_i,\rho_j)x^{\rho_i+\rho_j-2},\\[3pt]
 U_D(x;t)&=\mathfrak S_D(t) F_D(x;t)-C_D(q_0;t).
 \end{aligned}
```

纸面结论对上述所有选择一致成立，

```math
 \boxed{\displaystyle
 \frac1{|\mathcal A|}\sum_{m\in\mathcal A}\frac{J(m)}m
 =U_D(x;t)+O(k/h).}
 \qquad (1)
```

特别地，冻结命题若成立，则每一组允许的 $`D,t,x`$ 都要满足 $`U_D(x;t)\ge-1/1152-O(k/h)`$。这是必要条件。这里 $`D`$ 不必含有一整段小素数。

## 2. 弧外用同一个等比和

记 $`N=|\mathcal A|=y/D+O(1)\asymp y/D`$。在 $`\mathcal M(Q)`$ 外，任意 $`a/D`$ 约分后的分母都不超过 $`Q`$，所以

```math
 \|D\alpha\|_{\mathbb R/\mathbb Z}\ge DQ/n.
```

于是对 $`\mathcal A`$ 的任意连续一段 $`\mathcal B`$，

```math
 \left|\sum_{m\in\mathcal B}e(-m\alpha)\right|
 \le\frac2{|1-e(-D\alpha)|}\ll\frac n{DQ}.
 \qquad (2)
```

在 $`[n,2n]`$ 上，题面 $`L_m`$ 单调且至多取两个值。按这两个值分段后，$`1-K_m(\alpha)`$ 在每段上固定，模长至多为 2。对 $`1/m`$ 作分部求和，(2) 给出

```math
 \left|\frac1N\sum_{m\in\mathcal A}
 \frac{1-K_m(\alpha)}m e(-m\alpha)\right|
 \ll\frac1{NDQ}.
```

乘上 $`|S(\alpha)|^2`$ 的全圆积分 $`O(nH)`$，弧外项的平均值在绝对值上至多为 $`O(nH/(yQ))=O(H^{-3})`$。这里是**先平均，再取绝对值**，没有得到逐项绝对值的平均界。

## 3. 辅助弧主项在数列上的投影

保留 067 的全部中心配对。按 068 第 4 节处理移位、素数范围及小截断，得到

```math
 \begin{aligned}
 \frac{J(m)}m
 &= E_n^{(Q)}(m)-\frac{M_m(m)}m\\[3pt]
 &\quad+\Re\sum_{i,j\in\mathcal I_0}
 s_i s_j V_{ij}(m)\mathcal K_m(\chi_i,\chi_j)+O(k/h).
 \end{aligned}
 \qquad (3)
```

这里 $`V_{ij}(v)=\mathrm B(\rho_i,\rho_j)v^{\rho_i+\rho_j-2}`$。保留 066 的权 $`a_i=s_i n^{\rho_i-1}`$。由实部范围以及 $`|\Im\rho_i|\le h^{24}`$，

```math
 |V_{ij}(m)-V_{ij}(x)|\ll |a_i a_j|h^{24}/H^2 .
```

用 $`|\mathcal K_m|\ll h`$ 和 $`\sum_i|a_i|\ll1`$，可将 (3) 的 $`V_{ij}(m)`$ 换成 $`V_{ij}(x)`$。再按 066 第 3 节，把 $`\mathcal K_m`$ 写回 $`\sum_{q\le Q}C_q(m)`$，新增总误差 $`O(h e^{-h})`$。

对 $`(a,q)=1`$，先按完整周期求和，再处理末尾，有

```math
 \frac1N\sum_{m\in\mathcal A} e(-am/q)
 =\mathbf1_{q\mid D}e(-at/q)+O(q/N).
 \qquad (4)
```

在 $`q\nmid D`$ 时每连续 $`q`$ 项的和恰为零。若 $`q\mid D`$，相位处处相同。按 065 第 1 节定义，每个 $`C_q`$ 至多有 $`q`$ 个这样的相位，每个系数模长不超过 1，因为两个 Gauss 和模长都至多为 $`\varphi(q)`$。故每个配对投影的总误差

```math
 \ll Q^3/N\ll Q^5/(nH^4).
```

由 $`Q\le n^{1/8}`$ 和权的总和界，合计仍可忽略。

剩下的 $`q\mid D`$ 自动满足 $`q\le Q`$。每个非零 $`C_q`$ 都要求两端导子整除 $`q`$，故任一端导子不整除 $`D`$ 的配对都消失。若两端都整除 $`D`$，取 $`L=\mathrm{lcm}(d_i,d_j)`$。按 065 式 (2) 展开 $`D`$ 中未含于 $`L`$ 的素数，或直接用该文第 2 节的有限群反演，有

```math
 \sum_{q\mid D} C_q(t)
 = C_L(t)\frac{\mathfrak S_D(t)}{\mathfrak S_L(t)}
 =\mathfrak S_D(t) B_D(i,j;t).
```

故 (3) 中心的配对和投影后即为 $`\mathfrak S_D(t)F_D(x;t)`$，精度满足 (1)。

## 4. 冻结主弧与剩余误差

按 [056 第 3 节](056-progression-spread.md)，把 $`M_m(m)/m`$ 中的题面分母上限固定到 $`q_0`$。所用的素数和估计及改变截点的误差合计 $`O(H^{-8}+h/H)`$。再按 (4) 平均，同样只留 $`q\mid D`$，新增误差 $`O(q_0^3/N)`$，得到 $`C_D(q_0;t)`$。结合第 2、3 节即得 (1)。

例如 $`t=0`$ 时，$`B_D(i,j;0)`$ 只在两端特征互为共轭时非零，值为 $`\chi_i(-1)`$。同一条特征上的不同零点仍会相互作用，单个 Beta 因子一般也不是非负实数。

## 5. 核验范围

[ProgressionProjection.lean](../lean/ProgressionProjection.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ProgressionProjection.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ProgressionProjection.phase | 本原单位根沿数列求和的误差至多是剩余项数 |
| BOC.ProgressionProjection.project | 任意有限加权频率表的整除投影及误差 |
| BOC.ProgressionProjection.prune | 两端导子的最小公倍数对投影的限制 |
| BOC.ProgressionProjection.exterior | 给定分母下界后，任意一段的等比和上界 |

弧外的距离界、积分、零点表和冻结主弧的合并为纸面推导。下一步检查能否选取含指定导子的模数，使同一条数列中几乎每一项都接近 (1) 的主项。冻结命题未证。
