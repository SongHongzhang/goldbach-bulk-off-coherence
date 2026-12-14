# 048 · 负修正只需检查哪些偶数

2026-12-14 · [题面](../README.md) · [前一篇](047-prime-exchange.md) · [Lean](../lean/CanonicalSupport.lean)

[047](047-prime-exchange.md) 固定了负修正比例和截点。这里允许两者随和数变化。先证明可以把导子的缺失部分换成使负系数绝对值最大的选项，再将交换所得素数集补成实际偶数。整个比较针对 [041](041-progression-mean.md) 的显式表达式，不要求未证的剩余积分估计。

## 1. 只保留一个初段和一个幂次

令 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$、$`t=\log k`$、$`\eta_n=k^3 h^{-1/4}`$。记

```math
 P_n=\mathfrak S(n)-M(n)/n+K_n,\qquad
 \Phi(n)=\max(0,-P_n).
```

这里 $`K_n`$ 沿用 [039 式 (1)](039-arc-residue.md)。若 [036](036-arc-list.md) 的表中有导子 $`d\le Y=\exp(c_0 H/h)`$ 的特征 $`\xi`$，写 $`\beta=1-\lambda/H`$ 为 [038](038-arc-exception.md) 确定的实零点，$`b=d/(d,n)`$，则

```math
 K_n=\mathfrak S(n)e^{-2\lambda}\xi(-1)\mu(b)
 \prod_{\substack{\ell\mid b\\\ell>2}}\frac1{\ell-2}.
 \qquad (1)
```

若没有该项则 $`K_n=0`$。全文以 $`\ell,p,q`$ 表示素数。考虑以下偶数族 $`\mathcal C`$，每个成员均要求按**自身**的参数有上述小导子表项，且 $`\lambda\le k`$。

| 特征及导子 | 允许的缺失部分 $`b_0`$ |
| --- | --- |
| $`\xi(-1)=-1`$ | $`1`$，若 $`6\mid d`$ 也可取 $`6`$ |
| $`\xi(-1)=1`$ 且 $`2\mid d`$ | $`2`$，若 $`3\mid d`$ 也可取 $`3`$ |
| $`\xi(-1)=1`$ 且 $`2\nmid d`$ | $`d`$ 的最小素因子 |

对这样的 $`d,b_0`$ 取 $`y\ge1`$，令

```math
 m_0=\mathrm{lcm}(2,d/b_0)
 \prod_{\substack{\ell\le y\\\ell\nmid 2d}}\ell,\qquad
 m=m_0 r^j,\qquad j\in\mathbb Z_{\ge0}.
 \qquad (2)
```

若 $`b_0`$ 为奇数就取 $`r=2`$，否则取 $`m_0`$ 的最小奇素因子。后一情形在大导子下必有这样的素数。集合 $`\mathcal C`$ 由满足以上要求的 $`m`$ 组成。

**纸面结论。** 对每个充分大的偶数 $`n`$，若 $`\Phi(n)\ge2\eta_n`$，则存在 $`m\in\mathcal C`$，与 $`n`$ 对应同一个特征和零点，且

```math
 H\le\log m\le H+O(H/h),\qquad
 \Phi(m)\ge\Phi(n)-O(\eta_n).
 \qquad (3)
```

因而允许空集时将右边取零，有

```math
 \limsup_{2\mid n,\ n\to\infty}\Phi(n)
 =\lim_{X\to\infty}\sup\big(\{0\}\cup
 \{\Phi(m):m\in\mathcal C,\ m\ge X\}\big).
 \qquad (4)
```

## 2. 正的差距控制局部斜率

设 $`A`$ 为 $`n`$ 的不同素因子集。沿用 [046](046-cutoff-shift.md) 的记号，简写 $`S=S_A`$，$`Q=\lfloor\log_2(n+2)\rfloor^2`$。令

```math
 T_A=\Pr(V_A>Qe^{-\kappa_A}),\qquad
 a=\max(0,-K_n/S),\qquad F=S(a-T_A).
```

由 046 式 (3)，若 $`\Phi(n)\ge2\eta_n`$，则 $`K_n<0`$，且

```math
 F=\Phi(n)+O(h^{-1/2})\ge\eta_n,\qquad
 Sa\ge F,\qquad a\gg k^3 h^{-5/4}.
 \qquad (5)
```

最后一步用了 $`S\ll h`$。于是 $`b`$ 平方自由，$`\lambda\le(5/8+o(1))k`$，$`\log b=O(k)`$。后者来自 $`a\ll b^{-1/2}`$，因为 $`\ell-2\ge\sqrt\ell`$ 对 $`\ell\ge5`$ 成立，$`2,3`$ 只影响常数。

在 $`x=Qe^{-\kappa_A}`$ 到 $`xe^v`$ 之间用 046 式 (4)，取 $`v=h^{1/4}`$。直线近似的绝对误差为 $`O(1)`$，且增量不超过原先剩下的全部质量。因此

```math
 B_A v D_A\le S T_A+O(1)\le Sa+O(1),
 \qquad
 B_A D_A\ll \frac{Sa}{k^3}.
 \qquad (6)
```

最后一步用 $`Sa\ge k^3 h^{-1/4}`$。这条估计在 $`T_A`$ 很小时比只用 $`D_A\ll1`$ 有用。

## 3. 换成绝对值最大的负系数

若 $`b`$ 已在表中就取 $`b_0=b`$，保留并列。否则取对应行的第一个选项。实本原特征的导子奇数部分平方自由，二次幂部分为 $`1,4,8`$ 之一，奇素数处见 [040](040-even-bias.md) 的单位群论证，二次幂处用奇数平方恰覆盖模 $`2^\nu`$ 中模 8 为 1 的单位（$`\nu\ge3`$）。

将所有原先缺失、现在应有的奇素数补回，若新的缺失部分要求删去某个奇素数就删去，得到 $`A'`$。始终保留 2。暂时不变动 $`Q,\lambda`$，用 (1) 对 $`b_0`$ 计算新的比例 $`a'`$。写

```math
 c=S_{A'}/S,\qquad 1+g=a'/a,\qquad
 L=S(T_{A'}-T_A).
```

有 $`g\ge0`$，且

```math
 c(1+g)\ge1+g/2.
 \qquad (7)
```

如果只补回素数，则 $`c\ge1`$。真正需要检查的是第三行，设新缺失的最小素因子 $`p`$ 原来在 $`A`$ 中。令 $`q`$ 为 $`b`$ 的最小素因子，$`w=\prod_{\ell\mid b,\ \ell\ne q}(\ell-2)\ge1`$。于是 $`3\le p< q`$，且

```math
 1+g=w\frac{q-2}{p-2},\qquad
 c(1+g)\ge w\frac{q-1}{p-1}
 \ge1+\frac12\left(w\frac{q-2}{p-2}-1\right).
```

第一处不等式只用了删 $`p`$ 和补 $`q`$ 对奇异级数的影响，其他补回的素因子只会增大它。第二处清分母即可。

## 4. 相邻大素数的很小增益也足够

令 $`R=A'\setminus A`$。在同一个概率空间中让公共素数用同一次抽取，$`R`$ 中的素数另行独立抽取。令 $`I_\ell`$ 表示是否抽中 $`\ell`$。由 046 式 (1)，

```math
 Z=\sum_{\ell\in R}
 \left(I_\ell\log\ell+\frac{\log\ell}{\ell(\ell-2)}\right)
 \ge0,\qquad Z=O(k).
```

删去素数只会减小乘积并提高截点。若新乘积越过新截点，旧乘积必大于 $`xe^{-Z}`$。由于 $`Z`$ 与旧乘积独立，按 $`Z`$ 取条件期望并用 046 式 (4) 得

```math
 \begin{aligned}
 L&\le B_A\mathbb E\big[U_A(x)-U_A(xe^{-Z})\big]\\[3pt]
 &\le B_A D_A\,\mathbb E Z+O(k^2/\sqrt h).
 \end{aligned}
 \qquad (8)
```

关键是 $`\mathbb E Z\ll k g`$。当 $`g=0`$，并列时保留原选项，故 $`R`$ 为空。当 $`g\ge1`$ 用 $`Z=O(k)`$。若 $`0< g<1`$，前两行的比例只可能是正整数，可以排除。第三行若 $`p\mid b`$，比例仍是整数。否则上节的 $`w`$ 必须等于 1，且 $`q>p\ge3`$，所以 $`b=q`$，$`R=\{q\}`$。此时

```math
 \mathbb E Z\ll\frac{\log q}{q}\ll k g,\qquad
 g=\frac{q-p}{p-2}\ge\frac1q .
```

结合 (6)、(8)，对充分大的 $`n`$ 有 $`L\le Sa g/2+E`$，其中 $`0\le E\ll k^2/\sqrt h`$，特别地 $`E\le F`$。于是

```math
 F'=S_{A'}(a'-T_{A'})=c(F+Sa g-L)\ge F-E.
 \qquad (9)
```

当 $`c\ge1`$ 时直接得到。若 $`c\le1`$，从 $`F'-F`$ 中取出 $`(c-1)F\ge(c-1)Sa`$，再用 (7) 及 $`cS a g/2\le Sa g/2`$ 即得。这个比较允许奇异级数下降。

## 5. 补成偶数，重新核对表项

在 $`A'`$ 上以 $`\mathrm{lcm}(2,d/b_0)`$ 的素因子为必选集，以不整除 $`2d`$ 的素数为任选集。对数总量至多为 $`H+O(\log b+1)\le2H`$。由 047 式 (2)，在原来的 $`Q,a'`$ 下，可用 (2) 中 $`m_0`$ 的素因子集代替 $`A'`$，损失 $`O(\eta_n)`$。而且

```math
 \log m_0\le H+O(k).
```

因为任选部分乘积不增，新增的导子因子至多贡献 $`\log b`$ 和有界的二次幂调整。

按 (2) 选择最小的非负 $`j`$ 使 $`m\ge n`$。若 $`b_0`$ 偶，$`d`$ 被 4 整除，$`m_0`$ 中 2 的指数恰比 $`d`$ 中小一，乘奇素数幂会保留它。若 $`b_0`$ 奇则可随意乘 2 的幂。故 $`d/(d,m)=b_0`$，素因子集不变，且

```math
 0\le H'-H\ll k+\log r,\qquad H'=\log m,\qquad
 \log r\le\log d\ll H/h.
```

新截点的 $`Q`$ 只会增大。调整 $`\lambda`$ 为 $`\lambda'=(1-\beta)H'`$，利用 $`1-e^{-u}\le u`$ 及 $`\lambda e^{-2\lambda}\ll1`$，对差值的损失至多为

```math
 O\left(\mathfrak S(m)\frac{k+\log r}{H}\right)=O(1/h).
```

若 $`r\le H`$ 则用 $`\mathfrak S(m)\ll h`$。若 $`r>H`$，所有奇素因子都超过 $`H`$，由对数总量可知它们的倒数和为 $`O(1/h)`$，故 $`\mathfrak S(m)\ll1`$。

最后 $`d\le\exp(c_0 H'/\log H')`$，$`\lambda'\le\log\log H'`$。为核对入表，取 $`P=(m/2)^{1/100}`$。由 036 原表中 $`d`$ 超过 $`H`$ 的任何固定次幂，且

```math
 (1-\beta)\log d\ll k/h=o(1),\qquad
 \log P/\log d\gg h.
```

对模 $`d`$ 用 [Tao 讲义的定量 Linnik 定理 2(ii)](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/)，如 [041 第 3 节](041-progression-mean.md) 乘特征后求和。两项相对误差均为 $`O(H^{-10})`$。去掉素数幂得

```math
 \sum_{P\le\ell<2P}\xi(\ell)\log\ell
 =-\int_P^{2P} u^{\beta-1}\,du+O(PH^{-10}).
```

积分 $`\gg P/h`$，而未入新表时分部求和只给上界 $`O(P(H')^{-169})`$。所以仍为同一表项。用 038 的唯一性及 046 的平移公式换回 $`\Phi(m)`$，即证 (3)。

## 6. 与冻结命题的关系

- 由 041 式 (3)，冻结命题成立必要求 (4) 右边不超过 $`1/1152`$。
- 反过来，若 [045 式 (1)](045-bias-criterion.md) 的剩余积分估计成立，且有固定 $`\delta>0`$ 使每个充分大的 $`m\in\mathcal C`$ 都满足 $`\Phi(m)\le1/1152-\delta/t(m)`$，则冻结命题成立。这里 $`t(m)`$ 以 $`m`$ 重新计算。确实，(3) 保证 $`t(m)\sim t`$，$`\eta_n=o(1/t)`$，再用 045 的 $`J(n)/n=P_n+O(h^{-1/2})`$ 即可。

这项充分条件所需的两条估计都未证。没有把抽取模型的点态比较用于原积分本身。

## 7. 核验范围

[CanonicalSupport.lean](../lean/CanonicalSupport.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/CanonicalSupport.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.CanonicalSupport.slope | 由向右的差分和总质量界控制斜率 |
| BOC.CanonicalSupport.ratio | (7) 中两个素数比值的比较 |
| BOC.CanonicalSupport.gap | 相邻整数也有的相对增益下界 |
| BOC.CanonicalSupport.compare | 由增益、损失及奇异级数之比推出 (9) |
| BOC.CanonicalSupport.padding | 提高和数时指数因子下降的上界 |

耦合、均匀误差、偶数的构造、重新入表和整体归约均为纸面证明。冻结命题未证。
