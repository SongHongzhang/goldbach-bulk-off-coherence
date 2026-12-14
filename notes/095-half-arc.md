# 095 · 把逐点剩余项限制到平方根附近的分母

2026-12-14 · [题面](../README.md) · [上一节](094-joint-density.md) · [Lean](../lean/HalfArc.lean)

采用 Goldbach 项目提供的 [Main](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e2cca9593b78168ebcf790f9d0c976cf1b43b1fe/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean) 中的狄利克雷 GRH 定理。这一输入比 [094](094-joint-density.md) 所用的零点密度估计强。宽弧中现在只需保留极点。下面给出纸面推导。

## 1. 同一组弧覆盖所有中心和移位

沿用 094 的 $`H=\log n`$、$`h=\log H`$、$`S`$、$`\mathcal W`$、$`E(m)`$，改取

```math
 P=\sqrt n/H^{16},\qquad R=\sqrt n H,\qquad V_q=R/q .
```

弧半径仍为 $`V_q/n`$，因 $`2PR<n`$ 互不相交。对每个偶数 $`n\le m\le2n`$ 有

```math
 \begin{aligned}
 J(m)/m&=\mathfrak S(m)-M_m(m)/m+E(m)+O(1/h),\\[3pt]
 \sum_{\substack{n\le m\le2n\\2\mid m}}|E(m)|^2&\ll \sqrt n H^4 .
 \end{aligned}
 \qquad (1)
```

这里 $`\mathfrak S`$ 为完整奇异级数，$`M_m(m)`$ 保持题面截断。对 $`\mathcal W^c`$ 中的每个点，均有一个既约分数满足

```math
 \frac{\sqrt n}{H^{16}}< q\le\frac{\sqrt n}H,\qquad
 \|\alpha-a/q\|\le \frac H{q\sqrt n}.
 \qquad (2)
```

对 $`J(m)/m<-1/1152`$ 的偶数，[004](004-truncation.md) 给出的 $`\mathfrak S(m)-M_m(m)/m\ge-o(1)`$ 迫使 $`E(m)<-1/2304`$，只需 $`n`$ 充分大。因此**实际违反点数**为 $`O(\sqrt n H^4)`$。

## 2. 一条特征需要两种估计

对导子 $`d\le\sqrt n`$ 的本原特征 $`\chi`$，定义

```math
 A_\chi(u)=\sum_{l\le3n}\Lambda(l)\chi(l)e(lu/n)
 -\mathbf1_{d=1} n\int_0^3 e(ux)\,dx .
```

对 $`1\le V\le R`$，证明

```math
 \sup_{|u|\le V}|A_\chi(u)|\ll\sqrt n H(\sqrt V+H),\qquad
 \int_{-V}^V|A_\chi(u)|^2du\ll n V H^4 .
 \qquad (3)
```

取光滑函数 $`W`$ 支撑在 $`[1/(2n),3+1/n]`$，在 $`[1/n,3]`$ 等于 1，两端单调，$`W^{(j)}\ll_j n^j`$。在整数采样上恰好实现所需截断。记 $`I_s(u)=\int W(x)x^{s-1}e(ux)\,dx`$。

照 [091 第 2 节](091-wide-spectrum.md) 在 $`1+1/H`$ 上 Mellin 反演，移到实部 $`1/10`$，取高度 $`T_\chi\in[n^4,n^4+1]`$ 避开零点。因 $`|u|\le R`$，多次分部积分使横边和原线尾部任意省幂。极点贡献与上式减去的项相差 $`O(1)`$。由 Main 中的零点定理，越过的零点全为 $`1/2+\mathrm i\gamma`$，按重数计，每个单位高度区间有 $`O(H)`$ 个。由 091 的圆盘展开，左边线上 $`|L'/L|\ll H`$，因为圆盘内零点实部均为 $`1/2`$，与左边相距至少 $`2/5`$。

对 $`\sigma=1/10,1/2`$，在变量 $`\log x`$ 上用 Plancherel，得

```math
 \int_{\mathbb R}\big(|I_{\sigma+\mathrm it}(u)|^2+
 |\partial_t I_{\sigma+\mathrm it}(u)|^2\big)\,dt\ll1.
 \qquad (4)
```

对应的实变量积分至多是常数倍的 $`\int_0^4 x^{2\sigma-1}(1+\log^2 x)\,dx`$。另在 $`|t|>100V`$ 时，合并两段相位，导数为 $`t+2\pi ux`$，单调且模长至少 $`|t|/2`$。振幅 $`W(x)x^\sigma`$ 变差一致有界，分部积分得 $`I_{\sigma+\mathrm it}(u)\ll1/|t|`$。

左边线的 $`|t|\le100V`$ 部分用 (4) 和 Cauchy，其余用后一界，合计 $`O(n^{1/10}H(\sqrt V+H))`$。这个量的平方乘 $`V`$ 也在 (3) 的积分预算内，因为 $`V\le\sqrt n H`$。零点和中 $`100V<|\gamma|<T_\chi`$ 的部分按单位高度相加，至多 $`O(\sqrt n H^2)`$。

剩下 $`-\sqrt n\sum_{|\gamma|\le100V} n^{\mathrm i\gamma} I_{1/2+\mathrm i\gamma}(u)`$。每个单位区间上的函数模平方上确界至多是该区间上函数和一阶导数的平方积分之和的两倍，这由取一点再用微积分基本定理得到。由 (4) 和单位区间计数，采样值的平方和为 $`O(H)`$。总项数为 $`O(VH)`$，给出 (3) 所需的 $`O(\sqrt{nV}H)`$。

求积分时改用 $`u`$ 上的 Plancherel。两项的 Gram 矩阵元满足

```math
 \left|\int W(x)^2 x^{-1+\mathrm i(\gamma-\gamma')}\,dx\right|
 \ll\min(H,|\gamma-\gamma'|^{-1}).
```

对角线取第一项，第二项在对数变量上分部积分。单位高度计数给出绝对行和 $`O(H^2)`$。由 091 的二次型界，低零点部分的平方积分为 $`O(nVH^3)`$。这证明了 (3)。

## 3. 宽弧的平方系数

在 $`\alpha=a/q+u/n`$ 处令

```math
 B_q(u)=\frac{\mu(q)}{\varphi(q)}\,n\int_0^3 e(ux)\,dx.
```

对 $`S`$ 先补素数高次幂，再删与 $`q`$ 不互素的项，代价分别为 $`O(\sqrt n H^2)`$、$`O(H^2)`$。如 091 式 (2)，诱导特征换本原特征时每条另有 $`O(H^2)`$ 误差。主特征的极点项为 $`B_q`$。由分子正交性，结合 (3) 第二式和 $`|\tau(\overline{\chi_q})|^2/\varphi(q)\ll h`$，得到

```math
 \frac1n\int_{\mathcal W}|S-B|^2d\alpha
 \ll \frac{h}{n^2}\sum_{q\le P} q\cdot n V_q H^4
 \ll hH^4 PR/n=hH^{-11}.
```

这里 $`B`$ 在每条弧上等于相应的 $`B_q(u)`$。由 $`\int|S|^2\ll nH`$ 和 Cauchy，任一频率用 $`B^2`$ 替换 $`S^2`$ 的归一化误差均为 $`O(H^{-4})`$。

对偶数 $`n/2\le v\le5n/2`$，先求分子和，再将 $`u`$ 积分延长至全线。每个分母的积分补尾为 $`O(1/V_q)`$，而 $`V_q\ge H^{17}`$。由 [065 式 (6)、(7)](065-unit-average.md) 的极点情形，算术系数绝对和为 $`O(h)`$，延长分母的代价为 $`O(hP^{-1/h})`$。两个区间指示函数在 $`v/n`$ 处的卷积为 $`v/n`$，从而

```math
 \frac1v\int_{\mathcal W} S(\alpha)^2 e(-v\alpha)\,d\alpha
 =\mathfrak S(v)+O(H^{-4}).
```

对中心和两边移位用 [094 第 3 节](094-joint-density.md) 的全圆换权及截平估计。由 [045 第 3 节](045-bias-criterion.md)，移位中 $`|M_m(v)/m-\mathfrak S(v)|`$ 的平均为 $`O(1/h)`$。将移位项的 $`v/m`$ 改为 1 只需 $`O(h/\sqrt n)`$，故得 (1) 第一式。

## 4. 剩余分母带

用 $`\lfloor n/R\rfloor`$ 作 094 的 Dirichlet 逼近，立得 (2)。固定一次逼近，取 $`V=R/q`$。按模 $`q`$ 作特征展开，这次对分子逐个估计。由每条 Gauss 和至多 $`\sqrt q`$，所有展开系数绝对值之和至多 $`\sqrt q`$。故由 (3) 第一式，

```math
 |S(\alpha)|\ll n/\varphi(q)+\sqrt{nq}H(\sqrt V+H)
 \ll n^{3/4}H^{3/2}.
```

最后一步用 $`qV=\sqrt n H`$、$`qH\le\sqrt n`$，以及 $`n/\varphi(q)\ll\sqrt n H^{16}h`$。平方后照 094 第 4 节对两个长度作 Bessel 估计，就得到 (1) 第二式。

## 5. 核验范围

[HalfArc.lean](../lean/HalfArc.lean) 直接导入项目的 Main 及 [JointDensity](../lean/JointDensity.lean)，沿用 [009](009-marks.md) 的 Lean 4.36.0 和 Mathlib。需先有 Main、Exterior、JointDensity 的编译产物。以下五条引理严格核验只用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.HalfArc.onLine | 在实际 L 函数类型上取用临界带零点实部结论 |
| BOC.HalfArc.right | 在相同环境中取用右半带非消失结论 |
| BOC.HalfArc.sample | 从采样个数和采样平方和得到复和上界 |
| BOC.HalfArc.balance | 将频率宽度与分母的两项合并 |
| BOC.HalfArc.product | 平方差模长的二次估计 |

(1)–(4) 及例外数为纸面推导。没有在本次核验中重建 Main，也没有形式化从零点定理到 (3) 的步骤。再缩小例外集可用 [Zhou 等的均方定理](https://hexagonmath.org/pdf/2612.01454v1#page=2)。指定中心的 $`E(m)`$ 仍可能很负。
