# 047 · 任选素数可以换成从小到大的一段

2026-12-14 · [题面](../README.md) · [前一篇](046-cutoff-shift.md) · [Lean](../lean/PrimeExchange.lean)

在给定导子和缺失因子以后，和数仍然可以有任意多个别的素因子。它们对主弧和负修正都有影响。下面证明一条单侧比较。只要关心两者合起来最不利的情形，就可以在固定截点下把全部任选素因子换成从小到大的一段，乘积还不会增大。

## 1. 比较的量

沿用 [046 第 1 节](046-cutoff-shift.md) 的 $`H,h,Q,U_A,W_A,B_A,S_A,\kappa_A,V_A`$，再记 $`k=\log h`$。固定 $`a\in[0,1]`$，写

```math
 \begin{aligned}
 F(A)&=B_A\big(U_A(Qe^{-\kappa_A})-(1-a)W_A\big)\\[3pt]
 &=S_A\big(a-\Pr(V_A>Qe^{-\kappa_A})\big).
 \end{aligned}
 \qquad (1)
```

当 $`A`$ 恰为 $`n`$ 的全部素因子且 [045](045-bias-criterion.md) 的修正 $`K\le0`$ 时，取 $`a=-K/S_A`$ 就得到 $`F(A)=-(\Delta+K)+O(h^{-1/2})`$。所以要找较大的 $`F`$。

令 $`\Omega`$ 为必须保留的有限素数集，含 $`2`$。任选素数来自任意与之不交的素数集 $`\mathcal P`$。给定有限 $`E\subseteq\mathcal P`$，要求 $`A=\Omega\cup E`$ 满足 $`\sum_{p\in A}\log p\le2H`$。

**结论。** 存在 $`\mathcal P`$ 的有限初段 $`E_*`$，可以为空，满足

```math
 \prod_{p\in E_*}p\le\prod_{p\in E}p,\qquad
 F(\Omega\cup E_*)\ge F(A)-O(k^3 h^{-1/4}).
 \qquad (2)
```

常数与必选集、任选集、$`a`$ 和交换次数无关。两边共用原来的 $`Q`$ 和 $`a`$。如何把结果变回实际的偶数，留到下一步。

## 2. 先截去平移常数中很小的项

设 $`R=h^{1/4}`$，在 (1) 中用

```math
 \widetilde\kappa_A=\kappa_0-
 \sum_{\substack{p\notin A\\p\le R}}
 \frac{\log p}{p(p-2)}
```

代替 $`\kappa_A`$，所得函数记作 $`\widetilde F`$。平移常数的差为 $`O((\log R)/R)`$。由 046 式 (4) 以及斜率 $`D_A\ll1`$，

```math
 F(A)=\widetilde F(A)+O(k h^{-1/4}).
 \qquad (3)
```

只在交换前和全部完成后各用一次 (3)。这样处理以后，所有大于 $`R`$ 的素数都可以精确比较。

## 3. 加入一个素数的增量

以下 $`A`$ 为任一步的公共部分。令 $`x=Qe^{-\widetilde\kappa_A}`$，$`J(z)=U_A(x)-U_A(xe^{-z})`$。函数 $`J`$ 非减且 $`J(0)=0`$。对 $`p\notin A`$，记 $`A+p=A\cup\{p\}`$，令

```math
 z_p=\mathbf1_{p\le R}\frac{\log p}{p(p-2)},\qquad
 L_p=B_A\left(\frac{(p-1)^2}{p}J(z_p)+
 \frac{p-1}{p}J(z_p+\log p)\right).
```

直接分出含 $`p`$ 的除数，得到

```math
 \widetilde F(A+p)-\widetilde F(A)=
 \frac{\widetilde F(A)-L_p}{p-2}.
 \qquad (4)
```

确实，新上限为 $`y=xe^{-z_p}`$，累计权变为 $`U_A(y)+U_A(y/p)/(p-1)`$，总权乘以 $`p/(p-1)`$，$`B_A`$ 则除以 $`1-1/(p-1)^2`$。代入即得 (4)。

## 4. 从小到大比较阈值

置 $`\varepsilon=k^2 h^{-1/4}`$。对 $`p< q`$ 且都在 $`A`$ 外，证明

```math
 L_p\le L_q+C\varepsilon\,\mathbf1_{p\le R}.
 \qquad (5)
```

**小素数。** 当 $`p\le R`$，046 式 (4) 给出 $`J(z)=D_A z+O((1+|z|)^2/\sqrt h)`$。即使允许误差乘以 $`O(R)`$，仍得到

```math
 L_p=B_A D_A u(p)+O(\varepsilon),\qquad
 u(s)=\frac{(s-1)^2\log s}{s(s-2)}.
 \qquad (6)
```

这里两次平移都参与了主项。对 $`s\ge4`$ 有

```math
 u'(s)=
 \frac{(s-1)((s-1)(s-2)-2\log s)}{(s(s-2))^2}\ge0
```

因为 $`\log s\le s-1`$。在 $`s=3`$ 处导数为负，须单独比较 $`u(3)\le u(4)`$，这等价于 $`3^{32}\le4^{27}`$。故 (6) 的主项在整数 $`p\ge3`$ 上非减。

**大素数。** 对 $`q>R`$，有精确公式 $`L_q=B_A(1-1/q)J(\log q)`$。两个因子都非负且非减，因而在这段没有任何误差。

**跨过分界。** 若 $`p\le R< q`$，则

```math
 L_q\ge B_A(1-1/R)J(\log R)
 \ge B_A D_A(1-1/R)\log R-O(k^2/\sqrt h).
```

又 $`u(p)\le u(R)`$ 且 $`u(R)-(1-1/R)\log R=O((\log R)/R)`$。结合 (6) 即得 (5)。

## 5. 总误差怎样与集合大小脱钩

若还未形成初段，取最大的已选任选素数 $`q`$ 和最小的缺失任选素数 $`p`$，则 $`p< q`$。把 $`q`$ 暂时取出，剩下的集合记为 $`A`$。

- 若 $`\widetilde F(A+q)\le\widetilde F(A)`$，删去 $`q`$ 即可。
- 否则由 (4) 有 $`\widetilde F(A)>L_q`$。用 (5) 和 $`0< p-2< q-2`$ 得

```math
 \widetilde F(A+q)-\widetilde F(A+p)
 \le\frac{C\varepsilon}{p-2}\mathbf1_{p\le R}.
```

每一步都减小任选素数的乘积，故必定终止。每次交换后，所有不超过 $`p`$ 的任选素数已全部选中，后续不会再动它们。于是每个 $`p`$ 最多付费一次，总损失至多

```math
 C\varepsilon\sum_{3\le j\le R}\frac1{j-2}
 \ll k^3 h^{-1/4}.
```

全程对数总量只减不增。首尾应用 (3)，便证明了 (2)。

## 6. 核验范围

[PrimeExchange.lean](../lean/PrimeExchange.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/PrimeExchange.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.PrimeExchange.first | 比较 3 与 4 的阈值主项 |
| BOC.PrimeExchange.increasing | 求导并证明从 4 起的实数单调性 |
| BOC.PrimeExchange.ordered | 在所有不小于 3 的整数上比较 |
| BOC.PrimeExchange.marginal | (4) 的精确代数恒等式 |
| BOC.PrimeExchange.swap | 由阈值误差和较大素数的非负增量推出交换界 |

除数分解、截去平移尾项、渐近误差和整个迭代论证仍为纸面证明。这里尚未比较导子的不同缺失因子，也未控制剩余积分。冻结命题未证。
