# 050 · 对给定门槛只查一个素数初段

2026-12-14 · [题面](../README.md) · [前一篇](049-power-choice.md) · [Lean](../lean/SegmentTest.lean)

[049](049-power-choice.md) 把每个初段的幂次选择化成至多两个取值位置。本篇给定一个要检验的数 $`c`$，先从小到大比较加入素数的代价，**只对第一次越过门槛之前的那个初段做极值检验**。同一个初段适用于 049 中的整个位置区间。结论允许一个趋于零的误差带。

## 1. 选取规则与结论

沿用 049 的 $`B,h_0,H_0,Q_0,\lambda_0,I,\omega,f_A,R(\xi,\beta)`$，设 $`I`$ 非空。固定一个允许的缺失因子 $`b_0`$。必选素数来自 $`\mathrm{lcm}(2,d/b_0)`$，任选素数为不超过 $`H_0/4`$ 且不整除 $`2d`$ 的素数。按大小列为 $`p_0,\ldots,p_{N-1}`$，令 $`A_i`$ 包含必选素数和前 $`i`$ 个任选素数。

取 $`P=B^{1/4}`$、$`\varepsilon=B^{-1/8}`$。在 [046 式 (1)](046-cutoff-shift.md) 中只保留不超过 $`P`$ 的缺失素数，得到 $`\widetilde\kappa_A`$。对每个 $`i< N`$ 写 $`p=p_i`$、$`A=A_i`$、$`x=Q_0 e^{-\widetilde\kappa_A}`$。定义

```math
 Z_i=
 \begin{cases}
 B_A D_A\,\dfrac{(p-1)^2\log p}{p(p-2)},&p\le P,\\[7pt]
 B_A(1-1/p)\big(U_A(x)-U_A(x/p)\big)+B^{-1/5},&p>P .
 \end{cases}
 \qquad (1)
```

$`D_A=U_A(Q_0)-U_A(Q_0/e)`$。最后加的小正数只用于衔接两段。对充分大的 $`B`$，序列 $`Z_i`$ 非减。给定 $`0\le c\le1`$，取

```math
 j=\min\big(\{i< N:Z_i>c\}\cup\{N\}\big).
```

只对 $`A_j`$ 用 049 第 1 节的取值规则。各允许的 $`b_0`$ 分别选一次，取所有结果的最大值 $`R_c`$。若 $`B`$ 小或 $`I`$ 为空，约定 $`R_c=0`$。则对充分大的 $`B`$，一致地有

```math
 0\le R_c\le R(\xi,\beta),\qquad
 R_c\le c-3\varepsilon
 \quad\Longrightarrow\quad
 R(\xi,\beta)\le c+3\varepsilon.
 \qquad (2)
```

特别地，若想分辨的是某个常数 $`C`$，可以把 $`c`$ 稍微调低。例如取 $`c=C-4\varepsilon`$，一旦 $`R_c\le C-7\varepsilon`$，便得到 $`R\le C-\varepsilon`$。在误差带以内没有给出等号判定。

## 2. 基点处的单调性

小素数处，$`B_A`$、$`D_A`$ 都随集合扩张非减。后者是一个固定区间内的正权重。剩下的函数在整数 $`p\ge3`$ 上非减，已见 [047 第 4 节](047-prime-exchange.md)。

大素数处，集合的后续变化不会再改动 $`\widetilde\kappa_A`$。所以 $`x`$ 不变，区间 $`(x/p,x]`$ 只会扩大，除数权重也只会增加。

若 $`p_i\le P< p_l`$，令 $`A=A_l`$，用 $`p_l>P`$ 及 046 式 (4)，得

```math
 Z_l\ge B_A D_A(1-1/P)\log P
 +B^{-1/5}-O((\log B)^2/\sqrt B).
```

而 $`Z_i`$ 至多为 $`B_A D_A`$ 乘 $`(P-1)^2\log P/(P(P-2))`$。两项中的系数相差 $`O((\log P)/P)`$，已被 $`B^{-1/5}`$ 覆盖。因此可用单调查找确定 $`j`$。

## 3. 截点移动时的区间质量

写 $`h=B+\log\lambda`$，$`\lambda\in I`$，用 049 的 $`Q(h)`$。则 $`u=\log(Q(h)/Q_0)`$ 满足 $`0\le u\ll\log B`$。固定 (1) 的大素数分支，记

```math
 J_u=U_A(xe^u)-U_A(xe^u/p),\qquad s=B^{1/6}.
```

关键估计为

```math
 |J_u-J_0|\ll\frac{\log B}{B^{1/6}}(1+J_0).
 \qquad (3)
```

先说明这里可以把 046 的直线近似用在 $`x`$ 和 $`x/p`$ 两处。一般地，若 $`z`$ 在常数倍 $`H_0`$ 与常数倍 $`H_0^2`$ 之间，就有

```math
 U_A(ze^v)=U_A(z)+vD(z)+O((1+|v|)^2/\sqrt B),
 \qquad D(z)=U_A(z)-U_A(z/e).
 \qquad (4)
```

这一步需要检查素数预算。046 第 2、3 节的证明中将 $`Q`$ 改为 $`z`$，将 $`h`$ 改为 $`h_z=(\log z)/2\asymp B`$。仍用 $`\sum_{p\in A}\log p\le H_0`$，按 $`H_0`$ 分界给出 $`W_A\ll B`$。卷积绝对值求和的上限变为 $`ze^{h_z/2}=z^{5/4}`$，超过 $`H_0`$，故它以外属于 $`A`$ 的素数倒数和仍为 $`O(1/B)`$。局部区间上 $`\log d\gg B`$，其余步骤原样成立。因 $`p\le H_0/4`$，两个端点都满足所需范围。

若 $`\log p\le s`$，将 (4) 在 $`z=x`$ 处用于四个端点，一次项在作差时消去，误差 $`O(s^2/\sqrt B)=O(B^{-1/6})`$。

若 $`\log p>s`$，原区间的两端各向内取对数长度 $`s`$，各自质量都至多为 $`J_0`$。用 (4) 得

```math
 s\max\{D(x),D(x/p)\}\le J_0+O(s^2/\sqrt B).
```

移动后的质量差是两个端点增量的差，绝对值不超过两者中较大的一个。再次用 (4)，得到

```math
 |J_u-J_0|\le
 \frac{u}{s}\big(J_0+O(s^2/\sqrt B)\big)
 +O((1+u)^2/\sqrt B).
```

这证明了 (3)。长区间只需估计两端的斜率。

## 4. 一个初段同时控制所有位置

对当前的 $`\lambda`$，取 $`a=\omega e^{-2\lambda}`$。设

```math
 F_i=B_{A_i}\left(
 U_{A_i}(Q(h)e^{-\widetilde\kappa_{A_i}})
 -(1-a)W_{A_i}\right).
```

由 047 式 (4)，有精确递推

```math
 F_{i+1}=F_i+\frac{F_i-L_i}{p_i-2},
 \qquad (5)
```

其中 $`L_i`$ 是 047 第 3 节在当前截点下的阈值。对 $`p_i\le P`$，在 $`Q_0`$ 用 046 式 (4)，各个对数位移均为 $`O(\log B)`$，于是 $`L_i=Z_i+O(B^{-1/4}(\log B)^2)`$。对 $`p_i>P`$，精确地有 $`L_i=B_A(1-1/p_i)J_u`$。由 (3)，两段一致满足

```math
 |L_i-Z_i|\le o(\varepsilon)(1+Z_i).
```

因为 $`0\le c\le1`$，得到

```math
 i< j\ \Longrightarrow\ L_i\le c+\varepsilon,\qquad
 j\le i< N\ \Longrightarrow\ L_i\ge c-\varepsilon.
 \qquad (6)
```

若 $`F_j\le c-\varepsilon`$，则**每个** $`F_i\le c+\varepsilon`$。确实，若更早就有 $`F_i>c+\varepsilon`$，(5)、(6) 会使它一直非减到 $`j`$，出现矛盾。从 $`j`$ 开始则由 (5)、(6) 保持 $`F_i\le c-\varepsilon`$。全程没有把误差反复乘以 $`1+1/(p_i-2)`$。

由 047 式 (3) 及 049 式 (5)，有 $`F_i=f_{A_i}(\lambda)+o(\varepsilon)`$，对 $`i,\lambda`$ 一致。第 049 篇舍去的右端点贡献也为 $`o(\varepsilon)`$。若 $`R_c\le c-3\varepsilon`$，则对每个 $`\lambda`$ 都有 $`F_j\le c-\varepsilon`$，继而所有 $`F_i\le c+\varepsilon`$。换回 (2) 中的截断值即得结论。$`R_c\le R`$ 由候选集的包含关系直接得到。

## 5. 固定门槛的上极限检验

对每个固定 $`0< c<1`$，令 $`V(c)`$ 为 049 式 (4) 右边将 $`R`$ 换成 $`R_c`$ 的结果。令 $`V`$ 为未换时的上极限。则

```math
 V=\sup\big(\{0\}\cup\{c\in(0,1):V(c)\ge c\}\big).
 \qquad (7)
```

若 $`c>V`$，则 $`V(c)\le V< c`$。若 $`c< V`$，沿某列大导子有 $`R`$ 超过 $`c`$ 一个固定正量。由 (2) 必有 $`R_c>c-3\varepsilon`$，故 $`V(c)\ge c`$。这两个方向已足够，不必假设 $`V(c)`$ 单调。

因此，要在 [045 剩余积分估计](045-bias-criterion.md) 的前提下推出冻结命题，只需对某个固定 $`c<1/1152`$、$`c>0`$ 证明 $`V(c)< c`$。反之，冻结命题若成立，每个 $`c>1/1152`$、$`c<1`$ 都必须满足 $`V(c)< c`$。尚未证明这些零点限制或积分估计。

## 6. 核验范围

[SegmentTest.lean](../lean/SegmentTest.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/SegmentTest.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.SegmentTest.threshold | 任意有限递推中的越界前后比较，包括空初段和完整初段 |
| BOC.SegmentTest.band | 将相对误差化为有界门槛两侧的绝对误差 |
| BOC.SegmentTest.endpoints | 由斜率上界及两端点增量控制区间质量变化 |

解析估计、(1) 的整体单调性、(2) 和 (7) 为纸面证明。冻结命题未证。
