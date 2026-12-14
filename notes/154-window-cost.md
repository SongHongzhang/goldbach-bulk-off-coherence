# 154 · 径向窗能把频带压到多窄

2026-12-14 · [题面](../README.md) · [单侧间距](153-thin-gap.md) · [Lean](../lean/WindowCost.lean)

这一节是无条件的傅里叶分析。设 $`H\ge2`$，$`f`$ 连续，支撑在 $`[-H,1]`$，$`f(0)=1`$。记

```math
 \widehat f(u)=\int_{\mathbb R}f(t)e^{\mathrm iut}\,dt,\qquad
 I=[c-b,c+b],\qquad M=\frac1{2\pi}\int_I|\widehat f(u)|\,du .
```

其中 $`c`$ 任意，$`b>0`$。若 $`I`$ 外的同一归一化积分至多为 $`\epsilon=e^{-K}`$，则对充分大的 $`K`$ 有

```math
 b\gg K/\sqrt H,\qquad
 \log(1+M)\gg K^2/b\quad (b\le1). \qquad (1)
```

因此当 $`K`$ 是 $`h=\log H`$ 的固定正倍数时，[153](153-thin-gap.md) 的半宽 $`\asymp h/\sqrt H`$ 已为最优量级。在该半宽上，带内绝对值积分的对数至少是 $`h\sqrt H`$ 量级。153 达到这两个量级，例如取 $`\epsilon=H^{-90}`$。该结论针对连续频率上的带外绝对值积分，对实际零点上的带符号和没有给出下界。

## 1. 将未知的最大幅度吸收到左边

调制掉中心频率，可设 $`c=0`$。记 $`A=\sup|f|`$，以 $`G`$ 表示只保留 $`I`$ 内频率的反演积分。由傅里叶反演，$`|G-f|\le\epsilon`$。以下第一步甚至只需 $`f`$ 支撑在 $`[-H,H]`$，故 $`M\le bH A`$。在 $`|t|\le R`$ 用次数小于 $`N`$ 的 Taylor 多项式 $`P`$ 逼近 $`G`$，有

```math
 |G(t)-P(t)|\le M\frac{(bR)^N}{N!}
 \le M(ebR/N)^N .\qquad (2)
```

第一步可直接把实轴上的复指数展开到 $`N-1`$ 阶，用其积分余项。

若一个次数至多 $`N`$ 的多项式在 $`[-1,1]`$ 上模长至多为 1，则在 $`x\ge1`$ 处模长至多为第一类 Chebyshev 多项式 $`T_N^*(x)`$。为看复系数的情形，先旋转后取实部，使指定外点取非负实值。若它超过此界，缩小到与 $`T_N^*`$ 在外点相等。两者的差在 $`N+1`$ 个余弦极值点上符号交替，连同外点将给出超过次数的根。常数情形直接成立。

取 $`R=3H,N=\lceil1000(1+bH)\rceil`$，写 $`q=bH(3e/1000)^N`$。在 $`[H,3H]`$ 上 $`f=0`$，故 $`|P|\le\epsilon+qA`$。变换 $`x=2-t/H`$ 将这段送到 $`[-1,1]`$，将 $`[-H,H]`$ 送到 $`[1,3]`$。因 $`T_N^*(3)\le6^N`$，

```math
 A\le(6^N+1)(\epsilon+qA).
```

由 $`4\cdot6^N q\le1`$，得 $`A\le4\cdot6^N\epsilon`$，特别是 $`qA\le\epsilon`$。于是同一个多项式在 $`[-3H,3H]`$ 上满足 $`|P-f|\le2\epsilon`$。这一步允许窗在左侧非常大。

## 2. 靠近端点的外推

现在用 $`f=0`$ 在整个 $`[1,H]`$ 上成立。对 $`[1,R]`$ 作线性变换 $`x=(R+1-2t)/(R-1)`$，则 $`t=0`$ 对应

```math
 x_0=(R+1)/(R-1),\qquad
 \mathrm{arcosh}(x_0)\le\sqrt{8/R}\quad(R\ge2).
```

最后一步用 $`\cosh y\ge1+y^2/2`$。先取 $`R=H`$，上节的 $`P`$ 在区间内模长至多 $`2\epsilon`$，在原点至少为 $`1-2\epsilon`$。因此

```math
 1-2\epsilon\le 2\epsilon\exp(N\sqrt{8/H}),\qquad
 K\le \log4+O(b\sqrt H+1/\sqrt H).
```

这给出第一条下界。

## 3. 带内绝对值积分

这次不用支撑左端，只用 $`f(t)=0`$ 对 $`t\ge1`$ 成立。设 $`b\le1`$，重新取

```math
 N=\lceil10(K+\log(1+M))\rceil,\qquad R=N/(10b).
```

式 (2) 的误差至多 $`M(e/10)^N\le\epsilon`$。在 $`[1,R]`$ 重复上节外推得到

```math
 K\le\log4+\sqrt{80bN},\qquad
 K^2\ll b(K+\log(1+M)).
```

充分大时可吸收右端含 $`K`$ 的项，得到 (1)。特别地，这个代价已经出现在径向乘子本身，尚未算入零点数。

## 4. 可以放宽哪条假设

在 [152 的正交公式](152-radial-band.md) 中，算术侧只有 $`r=(l+m)/v`$ 为正整数的点。为单独取出 $`r=1`$，其实只需 $`f(\log k)=0`$ 对整数 $`k\ge2`$ 成立。第 2 节在一个完整区间上使用了零值。下一步检验仅在整数层上消失时，带宽能否进一步缩小。

[WindowCost.lean](../lean/WindowCost.lean) 按 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.WindowCost.extremal 在实多项式上用 Mathlib 的 Chebyshev 极值定理证明指数外推界，edge、interval 证明端点常数，absorb、width、size 证明代数步骤。傅里叶反演、Taylor 余项和完整渐近结论均为纸面推导。
