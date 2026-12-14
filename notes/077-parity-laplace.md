# 077 · 零余类上的奇偶特征平方和

2026-12-14 · [题面](../README.md) · [Lean](../lean/ParityLaplace.lean)

[069](069-progression-projection.md) 的零余类只保留互为共轭的特征。用概率密度 $`u e^{-u}`$ 对尺度 $`nu`$ 平均，每一条特征的全部零点会合成一个模平方。奇特征给负号，偶特征给正号。

## 1. 判据

用 [066](066-conductor-gap.md) 的 $`H,h,k,\delta`$ 和 [067](067-incomplete-beta.md) 的表。取偶数 $`2\le D\le n^{\delta/2}`$，简记

```math
 S=\mathfrak S_D(0)=D/\varphi(D),\qquad
 M=C_D(q_0;0),\qquad C=1/1152.
```

对导子整除 $`D`$ 的非主本原特征，按重数取表内的零点，令

```math
 Z_\chi=\sum_{\rho\text{ 属于 }\chi}\Gamma(\rho)n^{\rho-1},
 \qquad E_\pm=\sum_{\chi(-1)=\pm1}|Z_\chi|^2.
```

若冻结命题成立，则一致有

```math
 \boxed{E_- - E_+\le \frac{C+S-M}{S}
 +O\left(\frac{k}{hS}\right).}
 \qquad (1)
```

例如只有一条奇实特征贡献一个实零点时，左侧就是 $`\Gamma(\beta)^2n^{2\beta-2}`$。一般情形不能丢掉偶特征，也不能把同一特征的平方拆成对角项。

## 2. 移动尺度，固定表

令 $`X=nu`$，先限于 $`h^{-6}\le u\le h^2`$。取 $`N=2\lfloor X/2\rfloor`$，在 069 中用基准 $`N`$、左端 $`X`$、长度 $`N/\log^2 N`$。因 $`D\le N^\delta`$，每次都可先投影到导子整除 $`D`$ 的配对。各次选择的辅助弧可以不同。

记 $`F(X)`$ 为用基准 $`n`$ 的固定表计算的 $`F_D(X;0)`$。实际数列平均为

```math
 S F(X)-M+O(k/h). \qquad (2)
```

为核对一致性，注意 $`\log N=H+O(k)`$。由 066 的密度界，两表各自的单端绝对权和有界，改用 $`X^{\Re\rho-1}`$ 至多增加因子 $`\exp(O(k^2/H))`$。

- 实部截点改变的项满足 $`H(1-\Re\rho)=14k+o(1)`$。取 066 的 $`\epsilon\le1`$，两表合计至多 $`O(h)`$ 项，故这部分单端权和为 $`O(h^{-13})`$。
- 高度截点改变的项有 $`|\Im\rho|\ge h^{24}/2`$。由 067 式 (2)，涉及它们的每个 Beta 因子都为 $`O(h^{-8})`$。乘上 $`S\ll h`$ 后仍够用。
- 两个冻结分母上限相差 $`O(Hk)`$，都与 $`H^2`$ 同阶。新增项各至多 $`O(h/H^2)`$。旧项用 [056](056-progression-spread.md) 的 $`|T'(v)|\ll v^{-2}`$ 和 $`q/\varphi(q)\ll h`$ 求和，代价也为 $`O(hk/H)`$。

## 3. 恢复完整积分

固定表满足 $`|F(nu)|\ll\max(1,u^{-1/5})`$，因为实部至少为 $`9/10`$。又有 $`0\le M\le S`$。按上述密度积分，补齐两端的代价至多为

```math
 O\left(h^{1-54/5}+h^3e^{-h^2}\right).
```

对有限表逐项用

```math
 \mathrm B(r,s)\int_0^\infty e^{-u}u^{r+s-1}\,du
 =\Gamma(r)\Gamma(s).
```

主特征只贡献极点，因为 [058](058-density-fourier.md) 所用的小导子无零点区排除了此范围内的 zeta 零点。其余特征与共轭特征的表按重数共轭对应，两个负号相消，单位类平均另给 $`\chi(-1)`$。非实共轭对按有序配对计两次，故

```math
 \int_0^\infty F(nu)u e^{-u}\,du=1+E_+-E_-.
```

若所取各段内所有偶数都符合下界，(2) 的平均至少为 $`-C`$，代入即得 (1)。所以超过含误差的门槛就有实际违反点。要反驳最终下界还需在无界尺度上做到这一点。

## 4. 核验范围

Lean 4.36.0 与 [009](009-marks.md) 的 Mathlib，严格检查通过，仅用标准三公理。

| 定理 | 内容 |
| --- | --- |
| BOC.ParityLaplace.pair | 正实部下的 Euler 积分与 Beta 因子 |
| BOC.ParityLaplace.block | 整个共轭双和恰为模平方 |
| BOC.ParityLaplace.threshold | 带误差的严格违反条件 |

移动表、尾界与数列平均为纸面推导。下一步检验带振荡的正权能否检测被 Gamma 因子压小的高虚部项。冻结命题未证。
