# 060 · 一个过低的中心修正会在整条数列中重现

2026-12-14 · [题面](../README.md) · [前一篇](059-exterior.md) · [Lean](../lean/ProgressionTail.lean)

[059](059-exterior.md) 在一个倍增区间上控制弧外系数。这里利用实零点出现时特意多保留的分母，把结论限制到每一条指定的等差数列上。再用生成函数估计含很多额外素因子的整数。由此得到一个无条件的必要条件，涉及的导子可以大到 $`\exp(\eta\log n/\log\log\log n)`$。

## 1. 结论

取充分大的偶数 $`n`$，沿用 059 的 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$，固定 $`A=2`$ 以及对应的 $`\eta>0`$。用该文的 $`Y=\exp(\eta H/k)`$、$`Q`$、$`d`$、$`\lambda`$ 和 $`P_n(m)`$。无保留的实零点时约定 $`d=1`$，含 $`\theta_d`$ 的项仍为零。取

```math
 z=\frac{\eta H}{4k},\quad D=\mathrm{lcm}\left(d,\prod_{p\le z}p\right),
 \quad q_0=\lfloor\log_2(n+2)\rfloor^2.
```

对每个偶余类 $`t\bmod D`$，令 $`\mathcal A_t=\{m\in[n,2n]\cap\mathbb Z:m\equiv t\bmod D\}`$。记

```math
 \begin{aligned}
 \mathfrak S_D(t)&=\prod_{p\mid D}\left(1+\frac{c_p(t)}{(p-1)^2}\right),\\[3pt]
 C_D(x;t)&=\sum_{\substack{q\mid D\\q\le x}}
 \frac{\mu(q)^2 c_q(t)}{\varphi(q)^2}T(x/q),\\[3pt]
 U_D(t)&=\mathfrak S_D(t)(1+e^{-2\lambda}\theta_d(t))-C_D(q_0;t).
 \end{aligned}
```

这里 $`c_q`$ 为 Ramanujan 和，$`T(y)`$ 是 [056 式 (1)](056-progression-spread.md) 的平方 sinc 积分。

**纸面结论。** 任取固定 $`B>0`$。在每条 $`\mathcal A_t`$ 上，除至多 $`O_B(e^{-BH/h})`$ 的比例外，均有

```math
 J(m)/m=U_D(t)+O_B(k/h).
 \qquad (1)
```

特别地，记 $`C=1/1152`$。存在常数 $`c_B>0`$，若

```math
 P_n(n)<-C-c_B k/h,
 \qquad (2)
```

则 $`\mathcal A_n`$ 中除上述比例以外的每个偶数都违反题面下界。所以冻结命题成立必有

```math
 P_n(n)\ge-C-O(k/h)
 \qquad (3)
```

对所有充分大的偶数成立。这个方向不需要任何逐点弧外假设。

## 2. 全区间的例外数为什么足够

由素数定理，$`\prod_{p\le z}p=Y^{1/4+o(1)}`$。若有保留的实零点，则 $`d\le Y`$、$`Q=Y^2`$。若没有，则 $`d=1`$、$`Q=Y`$。两种情形都有

```math
 D/Q\le Y^{-1/2},\qquad D=n^{o(1)}.
```

所以每条数列长 $`(1+o(1))n/D`$，即使把 059 的全部坏项都分给同一条数列，比例也至多

```math
 \ll DH^8/Q\le H^8Y^{-1/2}\ll_B e^{-BH/h},
```

因为 $`h/k\to\infty`$。在剩下的项上 $`J(m)/m=P_n(m)+O(k/h)`$。接下来要在数列上固定 $`P_n(m)`$ 的主要部分。

## 3. 模数之外的素因子

令 $`\mathcal P=\{p:z< p\le H^3,\ p\nmid D\}`$，取

```math
 a=\left\lceil(2B+4)H/h^2\right\rceil .
```

若 $`m`$ 含有至少 $`a`$ 个属于 $`\mathcal P`$ 的不同素因子，则必有一个大小为 $`a`$ 的子集 $`F`$，其乘积 $`g_F`$ 整除 $`m`$。对每个这样的子集，都有 $`g_F\le H^{3a}=n^{o(1)}`$ 且 $`(g_F,D)=1`$。由中国剩余定理，$`\mathcal A_t`$ 上的整除比例至多 $`1/g_F+O(D/n)\le2/g_F`$，对 $`F,t`$ 一致。

取 $`x=\sqrt H`$。坏项比例至多

```math
 \begin{aligned}
 2\sum_{\substack{F\subseteq\mathcal P\\|F|=a}}\frac1{g_F}
 &\le 2x^{-a}\prod_{p\in\mathcal P}(1+x/p)\\[3pt]
 &\le 2\exp\left(x\sum_{p\in\mathcal P}\frac1p-a\log x\right)
 \ll_B e^{-BH/h}.
 \end{aligned}
```

的确，倒数和即使用全体整数的调和和也只有 $`O(h)`$，而 $`a\log x\ge(B+2)H/h`$。因此对其余的 $`m`$，

```math
 \sum_{\substack{p\mid m\\p\nmid D}}\frac1p
 \le a/z+O(H/H^3)\ll_B k/h^2 .
 \qquad (4)
```

超过 $`H^3`$ 的不同素因子个数用 $`O(H)`$ 就够。这里只对中心作筛选，移位已经由 059 一致处理。

## 4. 单独比较中心的两项

对满足 (4) 的整数，模数外的绝对局部系数之和为

```math
 \sum_{p\nmid D}\frac{|c_p(m)|}{(p-1)^2}
 \ll_B k/h^2+1/z .
```

全部平方自由分母的绝对系数和 $`O(h)`$，所以提取一个外部素因子后总贡献为 $`O_B(k/h)`$。用 [056 第 3 节](056-progression-spread.md) 同时得到

```math
 \mathfrak S(m)=\mathfrak S_D(t)+O_B(k/h),\qquad
 M_m(m)/m=C_D(q_0;t)+O_B(k/h).
```

第二式仍用 [001](001-multiples-of-six.md) 对原题主弧的估计。$`Q_m=q_0+O(H)`$，共有分母上的 $`T`$ 变化带来 $`O(h/H)`$ 的总误差，新增分母也至多贡献这么多。由于 $`d\mid D`$，$`\theta_d(m)`$ 在数列上完全固定。与第 2 节结合，证明 (1)。

## 5. 原中心可以恰好在例外集内

现在取 $`t=n\bmod D`$。不能直接对 $`m=n`$ 使用 (1) 或 (4)。定义

```math
 W=\mathfrak S(n)/\mathfrak S_D(n)>0,\qquad
 V=\prod_{\substack{p\mid n\\p\nmid D}}\left(1-\frac1p\right)^{-1}.
```

由 [053 第 2 节](053-window-gap.md) 的倒数和估计，此处 $`z\ge H/h^3`$，故 $`V=1+O(k/h)`$、$`W=V(1+O(1/z))`$。由 [041 第 6 节](041-progression-mean.md) 对带符号分母的比较，对 $`0< x\le q_0`$ 一致有

```math
 C_D(x;n)\le C_D(q_0;n)+O(1).
```

把原题中心主弧的分母中整除 $`n`$ 却不整除 $`D`$ 的素因子分离出来。设这些素数的乘积为 $`R`$，$`w(r)=\mu(r)^2/\varphi(r)`$。仍按 041 的分解，

```math
 \begin{aligned}
 M_n(n)/n
 &=\sum_{r\mid R}w(r)C_D(q_0/r;n)+O(h/z+H^{-8})\\[3pt]
 &\le V C_D(q_0;n)+O(V-1+h/z+H^{-8})\\[3pt]
 &\le W C_D(q_0;n)+O(k/h).
 \end{aligned}
```

中间的 $`O(1)`$ 只对 $`r>1`$ 收取。最后使用 $`|C_D(q_0;n)|\ll h`$。这就给出

```math
 P_n(n)\ge W U_D(n)-O(k/h).
```

若 (2) 成立，利用 $`W=1+O(k/h)`$，取足够大的 $`c_B`$，便能使 (1) 中的全部正常项满足 $`J(m)/m<-C`$。这证明了重现结论。固定 $`B=1`$ 得到 (3)。

## 6. 核验范围

[ProgressionTail.lean](../lean/ProgressionTail.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ProgressionTail.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ProgressionTail.tilt | 用生成函数控制指定大小子集的乘积权总和 |
| BOC.ProgressionTail.cover | 从逐子集计数界得到坏项并集的上界 |
| BOC.ProgressionTail.transfer | 带正乘子与两项误差的严格下界失效传递 |
| BOC.ProgressionTail.necessary | 从任意一个正常项的下界反推中心的必要条件 |

具体的整除计数、解析估计和 (1)–(3) 为纸面证明。下一步将这一导子范围代入实零点区间，检查候选偶数补足位长时的误差。冻结命题未证。
