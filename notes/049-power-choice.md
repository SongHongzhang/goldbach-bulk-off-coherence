# 049 · 每个素数初段只需比较两个位置

2026-12-14 · [题面](../README.md) · [前一篇](048-canonical-support.md) · [Lean](../lean/PowerChoice.lean)

[048](048-canonical-support.md) 中的偶数仍有一个任意大的幂次。下面把它从检验中去掉。对每个实零点、缺失因子和素数初段，只需要在一个固定截点计算累计权和斜率，再比较至多两个数。由此得到一条**只用导子、实零点和有限素数集合**的上极限公式。

## 1. 给定实零点后的检验

取导子 $`d`$ 充分大的实本原特征 $`\xi`$，取实零点 $`0<\beta<1`$，写

```math
 B=\log\frac1{1-\beta},\qquad
 \log d=c_0 e^{h_d}/h_d,\quad h_d>2.
```

常数 $`c_0`$ 与 048 相同。只考察 $`B`$ 充分大时的下列区间。若 $`B`$ 小或区间为空，检验值记作零。

```math
 \begin{aligned}
 h_0&=\max(h_d,B-3\log B),\quad H_0=e^{h_0},\\[3pt]
 \lambda_0&=e^{h_0-B},\quad K=2\log B,\quad I=[\lambda_0,K].
 \end{aligned}
 \qquad (1)
```

在 $`I`$ 非空时 $`h_0=B+O(\log B)`$。从 048 第 1 节的表中取 $`b_0`$。对 $`1\le y\le H_0/4`$，取

```math
 m_0=\mathrm{lcm}(2,d/b_0)\prod_{\substack{p\le y\\p\nmid 2d}}p,\qquad
 A=\{p:p\mid m_0\},\qquad
 \omega=\prod_{\substack{p\mid b_0\\p>2}}\frac1{p-2}.
```

乘积及集合均只取素数。令 $`n_0`$ 为不小于 $`\exp(H_0)`$ 的最小偶数，$`Q_0=\lfloor\log_2(n_0+2)\rfloor^2`$。用 [046](046-cutoff-shift.md) 的记号定义

```math
 \begin{aligned}
 x_0&=Q_0e^{-\kappa_A},\qquad
 D_A=U_A(Q_0)-U_A(Q_0/e),\\[3pt]
 M_A&=S_A\omega,\qquad D=B_A D_A,\\[3pt]
 f_A(\lambda)&=M_A e^{-2\lambda}
 -S_A\Pr(V_A>x_0)+2D\log(\lambda/\lambda_0).
 \end{aligned}
 \qquad (2)
```

$`B_A`$ 是 046 的欧拉乘积，与 $`B`$ 不同。置 $`[u]_1=\min(1,\max(0,u))`$。截到 1 足以分辨原题中的常数 $`1/1152`$。

**每个 $`A`$ 的取值规则。** 先取 $`\lambda_0`$。若下式有解，也取这个唯一的解。

```math
 \lambda\in I,\qquad \lambda\le\tfrac12,\qquad
 M_A\lambda e^{-2\lambda}=D .
 \qquad (3)
```

将所有允许的 $`b_0,A`$ 和上述位置上的 $`[f_A(\lambda)]_1`$ 的最大值记作 $`R(\xi,\beta)`$。不同初段只有有限个。式 (2) 用实常数及无限乘积，未给出浮点数或有限精度下的判定算法。

## 2. 上极限公式

沿用 048 的 $`\Phi(n)=\max(0,-P_n)`$。有纸面等式

```math
 \limsup_{n\to\infty,\ 2\mid n}[\Phi(n)]_1
 =
 \lim_{X\to\infty}\sup\Big(
 \{0\}\cup\{R(\xi,\beta):d\ge X\}\Big).
 \qquad (4)
```

右边取第 1 节说明的特征和零点。特别地，若冻结命题成立，则由 [041 式 (3)](041-progression-mean.md)，右边至多为 $`1/1152`$。若 [045 式 (1)](045-bias-criterion.md) 的剩余积分估计成立且右边严格小于 $`1/1152`$，则冻结命题成立。等号临界情形仍需定量余量。

## 3. 为什么只检查两个位置

令 $`h=B+\log\lambda`$。在 $`I`$ 上 $`0\le h-h_0=O(\log B)`$。令 $`n(h)`$ 为不小于 $`\exp(e^h)`$ 的最小偶数，$`Q(h)`$ 按原题计算。因此

```math
 \log\frac{Q(h)}{Q_0}=2(h-h_0)+O(1/H_0).
```

由素数定理及 $`\log d\le c_0 H_0/h_0`$，有 $`\log m_0\le H_0/2`$。故可将 046 式 (4) 用在基点 $`Q_0`$。取 $`T_A(Q)=\Pr(V_A>Qe^{-\kappa_A})`$，两次应用该式得到

```math
 S_A\big(\omega e^{-2\lambda}-T_A(Q(h))\big)
 = f_A(\lambda)+O((\log B)^2/\sqrt B).
 \qquad (5)
```

这里 $`\kappa_A`$ 一致有界，$`D_A\ll1`$。保持了整个指数函数，只有上限的改变使用直线近似。

求导得 $`f_A'(\lambda)=2(D-M_A\lambda e^{-2\lambda})/\lambda`$。函数 $`\lambda e^{-2\lambda}`$ 在 $`(0,1/2]`$ 严格递增，此后递减。故在闭区间上，除两端外只需检查 (3)。若一个内点在下降支上满足驻点条件，从那里到右端点函数 $`f_A`$ 非减。

在右端点 $`K`$，由 $`S_A\ll B`$ 得 $`M_Ae^{-2K}\ll B^{-3}`$。因 $`T_A\ge0`$，(5) 给出 $`[f_A(K)]_1\ll(\log B)^2/\sqrt B`$。所以去掉右端点只需支付同阶误差，得到第 1 节的取值规则。

## 4. 从偶数到零点

由 048 式 (4) 只需考虑该文的偶数族。记其中一个成员为 $`n`$，令 $`H=\log n`$、$`h=\log H`$。按定义 $`h\ge h_d`$、$`\lambda=e^{h-B}\le\log h`$。于是 $`B\ge h-\log\log h`$，所以 $`h\le2B`$ 且 $`\lambda\le K`$。因表中导子趋于无穷，$`B`$ 也趋于无穷。

**过早的和数。** 若 $`h< h_0`$，则 $`h_0=B-3\log B`$。将 $`h`$ 提至 $`h_0`$，分母上限只增不减，负修正幅度下降带来的损失至多为 $`2S_A\lambda_0\ll B^{-2}`$，这里 $`A`$ 暂指原素因子集。故只需看 $`h`$ 改为 $`\max(h,h_0)`$ 后的表达式。

**过长的素数初段。** 将原来的任选素数截到 $`H_0/4`$，保留全部必选素数，得到 $`A'`$。删去的素数满足

```math
 \sum_{p\in A\setminus A'}\frac1p\ll\frac{\log B}{B}.
 \qquad (6)
```

若 $`H\le H_0`$，直接用 $`\sum_{p\in A}\log p\le H`$。若 $`H>H_0`$，超过 $`H`$ 的部分同理为 $`O(1/h)`$，在 $`(H_0/4,H]`$ 上由 [Mertens 公式](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 及 $`h-h_0=O(\log B)`$ 得 (6)。

删除使乘积逐点不增、截点不降，所以 $`T_{A'}\le T_A`$。同时 $`S_{A'}/S_A\ge1-O((\log B)/B)`$。于是对固定 $`a,Q`$，截到 1 以后有

```math
 [S_{A'}(a-T_{A'}(Q))]_1
 \ge [S_A(a-T_A(Q))]_1-O((\log B)/B).
```

这里只把相对损失乘在整个正差值上。若分开比较两项，直接乘上 $`S_A`$ 就可能失去所需精度。由 046 式 (3)、本篇式 (5) 及第 3 节的极值比较，得到

```math
 [\Phi(n)]_1\le R(\xi,\beta)
 +O\left(h^{-1/2}+\frac{(\log B)^2}{\sqrt B}\right).
 \qquad (7)
```

这就给出 (4) 的一个方向。

## 5. 反过来从零点构造偶数

对 (1) 非空的任一特征、零点及一个取值位置，令 $`h=B+\log\lambda`$、$`H=e^h`$。以 (2) 所用集合对应的 $`m_0`$ 为底数，按 048 式 (2) 选 $`r`$，以最小幂次 $`j\ge0`$ 使 $`m=m_0 r^j\ge\exp H`$。由于 $`\log m_0\le H_0/2`$，

```math
 H\le H'=\log m< H+\log r,\qquad
 d/(d,m)=b_0.
```

此处 $`d\le\exp(c_0 H/h)`$，$`\log r\le\log d`$。由 048 第 5 节的两种大小比较，改变指数项的损失为 $`O(1/h)`$，而截点只会增大。

还要核实 $`\xi`$ 确实属于 $`m`$ 的表。由 [Siegel 定理，Tao 讲义定理 62](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)，对任意固定 $`\epsilon>0`$ 有 $`B\le\epsilon\log d+O_\epsilon(1)`$，即 $`B=o(\log d)`$，此步不提供有效阈值。因为 $`\log H'=B+O(\log B)`$，所以 $`d`$ 超过 $`H'`$ 的任意固定次幂。又

```math
 (1-\beta)\log d\ll(\log B)/B,\qquad
 (1-\beta)H'\le(2+o(1))\log B.
```

对 $`P=(m/2)^{1/100}`$，用 [定量 Linnik 定理 2(ii)](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/) 如 048 第 5 节估计，特征加权素数和的主项模长 $`\gg P/B`$，误差 $`O(P(H')^{-10})`$。这足以保证入表，且 $`h\ge h_d`$ 保证导子满足新上限。因此由 (5)、046 的主弧公式及 [038](038-arc-exception.md) 的唯一性，

```math
 [\Phi(m)]_1\ge[f_A(\lambda)]_1-O((\log B)^2/\sqrt B).
 \qquad (8)
```

这里无需 $`m`$ 还满足 048 特别选取的 $`\lambda\le\log h`$，只需它是具有该小导子表项的实际偶数。随着 $`d`$ 趋于无穷，非空区间要求 $`B`$ 趋于无穷，构造出的 $`m`$ 也趋于无穷。结合 (7) 即得 (4)。

## 6. 核验范围

[PowerChoice.lean](../lean/PowerChoice.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/PowerChoice.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.PowerChoice.bump_deriv | 计算驻点方程左边去掉常数因子后的导数 |
| BOC.PowerChoice.rising、BOC.PowerChoice.falling | 分界点两侧的严格递增及非增性 |
| BOC.PowerChoice.score_deriv | 去掉加法常数后对 (2) 求导 |
| BOC.PowerChoice.candidates | 正闭区间上存在最大点，可取两端点或上升支的驻点 |
| BOC.PowerChoice.unique | 上升支上的驻点至多一个 |

舍去右端点的定量误差、区间压缩、初段截短、零点入表和 (4) 均为纸面证明。还需控制不同初段的取值和剩余积分。冻结命题未证。
