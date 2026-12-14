# 080 · 指定相位无法实现时的短整数关系

2026-12-14 · [题面](../README.md) · [Lean](../lean/ShortRelation.lean)

[079](079-band-gram.md) 直接检测真实窗口。这里先让不同高度的相位自由变化，再问哪些关系能阻止它们同时实现。

## 1. 结论

在 [078](078-phase-erase.md) 式 (1) 合并同频项之前，列出非主表项中所有不同的正绝对虚部 $`\gamma_1,\ldots,\gamma_d`$。沿用 $`L=H/h^3`$，由 [066](066-conductor-gap.md) 有 $`d\ll h`$。假设 $`d\ge1`$。

给高度 $`\pm\gamma_j`$ 分别赋增量 $`\pm\theta_j`$，实零点取零。保留原有的 $`n^{r+s-2}`$，将每个有序对的窗口相位替换成两端增量之和的复指数，所得实数记为 $`F(\theta)`$。这给出 $`F(v\gamma)=A(v)`$。即使两个不同配对的虚部之和相同，也要先分别替换。

若窗口涉及的偶数均满足冻结下界，则对任意 $`\theta`$，至少有下列一项成立。

- $`F(\theta)\ge -O(k/h)`$，常数与相位无关。
- 存在非零整数向量 $`m`$ 使

```math
 \|m\|_\infty\ll h^2dk,\qquad
 |m\cdot\gamma|\ll dk/L,\qquad
 \cos(m\cdot\theta)<0.
```

这里允许精确关系。若目标增量本身是 $`\theta=w\gamma`$，精确关系不能成为障碍，非零的近关系还须满足 $`|w||m\cdot\gamma|>\pi/2`$。

## 2. 同时逼近

取 $`\eta=h^{-2}`$，$`N=\lceil 4\pi/\eta\rceil`$，$`p=\lceil 8dk\rceil`$。定义

```math
 P(x)=\prod_{j=1}^d
 \left|\frac1N\sum_{a=0}^{N-1} e^{iax_j}\right|^{2p}
 =\sum_m a_m e^{im\cdot x}.
```

系数非负，总和为一，各坐标次数至多 $`p(N-1)`$。单坐标中，先将归一化等比和取 $`p`$ 次幂，系数和为一，至多有 $`p(N-1)+1`$ 项。模平方的常数项是这些系数的平方和。由 Cauchy 不等式，

```math
 a_0\ge (pN)^{-d}\ge e^{-4dk}
```

对充分大的 $`n`$ 成立，最后一步用了 $`d\ll h`$。若任一坐标到 $`2\pi\mathbb Z`$ 的距离至少为 $`\eta`$，等比和的模除以 $`N`$ 后至多为 $`\pi/(N\eta)\le1/4`$，从而 $`P(x)\le 4^{-2p}`$。

令 $`r=2p`$，取 [079](079-band-gram.md) 第 2 节的 $`r`$ 重均匀卷积，核为 $`K`$。由于核实且非负，

```math
 \int P(v\gamma-\theta)\,d\mu(v)
 =\sum_m a_m K(m\cdot\gamma)\cos(m\cdot\theta).
```

若窗口内没有一点能把全部坐标逼近到距离小于 $`\eta`$，左边至多为 $`4^{-2p}<a_0-4^{-r}`$。因此必有一项余弦为负且 $`K(m\cdot\gamma)>4^{-r}`$，否则常数项之外的负贡献总量至多为 $`4^{-r}`$。这给出 $`|m\cdot\gamma|<4r/L`$，如所需。

若能同时逼近，则各配对相位因子的改变量至多为 $`2\eta`$。合并前的绝对权和由 066 和 Beta 积分界为 $`O(h)`$，故 $`F(\theta)=A(v)+O(1/h)`$。代入 078 即得第一项。

## 3. 核验范围

Lean 4.36.0 与 [009](009-marks.md) 所列 Mathlib，严格通过，仅标准三公理。

| 定理 | 内容 |
| --- | --- |
| BOC.ShortRelation.collision | 总和为一的有限实数列的平方和下界 |
| BOC.ShortRelation.witness | 由加权和过小提取核值超过阈值且符号为负的一项 |

核构造和对真实表的应用为纸面推导。尚未证明真实零点表有显著负的自由相位，也没有排除所列近关系。
