# 062 · 哪些实零点区间能达到对数倒数的量级

2026-12-14 · [题面](../README.md) · [前一篇](061-wide-window.md) · [Lean](../lean/SparseConductor.lean)

[061](061-wide-window.md) 的两个区间都只有宽度上界。这里给出一个含第二项常数的上界，并在导子的不同素因子数受限时证明它可以达到。证明用到 [044](044-prime-tail.md) 在固定除数总权下的最小尾概率。

## 1. 结果

取 061 的固定参数 $`\eta,M`$、$`C=1/1152`$、$`H_d`$ 以及 $`\sigma_\pm(d,s)`$，令

```math
 x=\log H_d,\qquad k=\log x,\qquad t=\log k,\qquad
 G_c(x)=\frac{2x}{k}(t-c).
```

定义 $`R=R(d,s)`$。若 $`s=1`$ 且 $`d`$ 为奇数，取 $`R=p-1`$，其中 $`p`$ 是 $`d`$ 的最小素因子。其余情形取 $`R=1`$。写 $`[z]_+=\max(0,z)`$。有如下纸面上界，对全部趋于无穷的实本原导子一致成立。

```math
 2H_d\,\sigma_\pm(d,s)
 \le \left[\log\frac{e^\gamma G_1(x)}{C R}\right]_+
 +o(1/t).
 \qquad (1)
```

若 $`\nu(d)`$ 表示不同素因子个数，且对某个固定 $`\epsilon>0`$ 有

```math
 \log\nu(d)\le G_{1+\epsilon}(x),
 \qquad (2)
```

则在这个范围内，(1) 可将 $`\le`$ 换成等号，误差仍为 $`o(1/t)`$。结论同时适用于两档门槛。它描述的是 061 的检验区间，未断言存在命中区间的零点。

例如满足 (2) 且 $`\log R/k\to a\ge0`$ 时，

```math
 (\log d)\sigma_\pm(d,s)\longrightarrow
 \frac\eta2 [1-a]_+ .
 \qquad (3)
```

由 061 的必要方向，若冻结命题成立，则在 (2) 下，任取固定 $`0\le a<1`$ 和 $`0< c<\eta(1-a)/2`$，对所有充分大且 $`R\le x^a`$ 的这类导子，都没有 $`1-c/\log d\le\beta<1`$ 的相应实零点。这包含最小素因子随导子增长的情形。对于小素因子还可参考 [020](020-odd-bias.md) 和 [040](040-even-bias.md) 的独立常数。

## 2. 上界只需考虑接近最短位长的候选

记 (1) 右边的正部为 $`L`$。对通过检验的候选 $`m`$ 和网格点 $`\tau`$，令 $`H=\log m`$、$`h=\log H`$、$`A`$ 为素因子集，$`Q=Q_m`$。写

```math
 T_A=\Pr(V_A>Qe^{-\kappa_A}),\qquad
 S_A=W_A B_A,\qquad a_0=S_A\omega,
```

沿用 [046](046-cutoff-shift.md) 和 [051](051-zero-window.md) 的记号。由 051 式 (7)，两档都要求

```math
 a_0 e^{-2\tau H}\ge C+S_A T_A-O_M(h^{-1/2}).
 \qquad (4)
```

只看 $`2H_d\tau>L+t^{-2}`$ 的项，其余已满足所需上界。因 $`a_0\ll h`$，(4) 给出 $`2\tau H\le\log h+O(1)`$。于是

```math
 1\le H/H_d\ll t^2\log h,\qquad h=x+O(t).
```

后一式由取对数得到，先排除 $`h\ge2x`$ 再代回即可。

在 $`R>1`$ 时，缺失部分只能为 $`p`$。令 $`A'=A\cup\{p\}`$，由局部因子有

```math
 S_A=\frac{p-2}{p-1}S_{A'},\qquad
 a_0=\frac{S_{A'}}R.
```

在 $`R=1`$ 时令 $`A'=A`$，此时允许的缺失部分都给 $`\omega=1`$。因此总有 $`a_0\le W_{A'}/R\ll h/R`$，且 $`W_{A'}\ll h`$，即使额外补入一个素数也只增大有界倍。又因 $`e^{-2\tau H}\le CR/(e^\gamma G_1(x))`$，由 (4) 得

```math
 S_A T_A\ll h/G_1(x)\ll k/t .
 \qquad (5)
```

## 3. 补入缺失素数后使用尾概率下界

因 $`2\in A`$，$`B_A`$ 有绝对正常数下界。由 $`\kappa_A=O(1)`$ 和 046 第 2 节对单位对数区间的质量界，(5) 给出

```math
 W_A\Pr(V_A>Q)\ll 1+k/t.
```

若补入了 $`p`$，则有精确等式

```math
 \begin{aligned}
 W_{A'}\Pr(V_{A'}>Q)
 &=\frac p{p-1}W_A\Pr(V_A>Q)\\[3pt]
 &\quad+\frac{U_A(Q)-U_A(Q/p)}{p-1}.
 \end{aligned}
```

前项至多为原尾量的两倍。新增区间覆盖至多 $`O(1+\log p)`$ 个单位对数区间，所以第二项为 $`O(1)`$，对 $`p`$ 一致。

由 044 式 (3)、(4)，对任意固定 $`\delta>0`$，最终必须有

```math
 W_{A'}< e^\gamma G_{1-\delta}(h).
 \qquad (6)
```

确实，否则用 $`y=\exp(G_{1-\delta/2}(h))`$ 的素数初段比较，会得到

```math
 W_{A'}\Pr(V_{A'}>Q)
 \ge \exp\left((\delta/2+o(1))\frac{\log h}{\log\log h}\right),
```

矛盾。这个比较只用集合权和同一截点 $`Q`$，无需把 $`A'`$ 先还原成一个新的和数。

由 (4)、(6)、$`h=x+O(t)`$，

```math
 2H_d\tau
 \le \log\frac{e^\gamma G_{1-\delta}(x)}{CR}
 +o(1/t)
 \le L+O(\delta/t)+o(1/t).
```

先取最大值和上极限，再让 $`\delta`$ 趋于零，得到 (1)。

## 4. 素因子个数受限时的构造

设 (2) 成立，固定 $`0<2\delta<\epsilon`$，令 $`g=G_{1+\delta}(x)`$、$`y=e^g`$。先设

```math
 v=\log\frac{e^\gamma G_{1+2\delta}(x)}{CR}>0 .
```

因此若 $`R>1`$，就有 $`p=O(G_1(x))< y`$。用 [048 第 1 节](048-canonical-support.md) 表中每行第一个选项，即 $`1`$、$`2`$ 或 $`p`$，将所有不超过 $`y`$ 且不整除 $`2d`$ 的素数都放入初段。由于

```math
 \log m_0\le\log d+O(y)=o(H_d),
```

可以按原规则取幂次补到 $`2^{L_d}`$，底数为 2 或 3。所得候选满足 $`H=H_d+O(1)`$ 和 $`l^{100}\le d`$。$`A'`$ 包含全部不超过 $`y`$ 的素数，其余素因子来自导子。由 (2)，

```math
 \sum_{\substack{q\mid d,\ q>y\\q\ {\rm prime}}}\frac1q
 \le\nu(d)/y\le \exp(-2(\epsilon-\delta)x/k).
```

故由 Mertens 乘积公式，$`S_{A'}=e^\gamma g+O(1)`$，且 $`a_0=S_{A'}/R`$。对 $`T_A`$，忽略缺失的素数只会增大随机乘积。超过 $`y`$ 的素数被抽到的概率由上式控制。对初段应用 044 式 (4)，其中 $`\log(Qe^{-\kappa_A})=2x+O(1)`$，有界平移不改变该式的误差阶。于是

```math
 S_A T_A\ll x\left(\exp(-k-(\delta+o(1))k/t)
 +\exp(-2(\epsilon-\delta)x/k)\right)=o(1/t).
```

在 $`z=v/(2H_d)`$ 处，因 $`v=O(k)`$，有

```math
 F_m(z)=a_0 e^{-2zH}-S_A T_A
 =C\,\frac{t-1-\delta}{t-1-2\delta}+o(1/t).
```

这比 $`C`$ 多出约 $`C\delta/t`$，足以支付 051 的网格损失、计算误差以及两档门槛的变动。严格向右取网格点后仍会通过较高门槛，所以 $`2H_d\sigma_+\ge v`$。当 $`v\le0`$ 时，非负性已给 $`2H_d\sigma_+\ge[v]_+`$。由 $`L-[v]_+\ll\delta/t`$ 再令 $`\delta`$ 趋于零，证明匹配的下界。

最后 $`\log d=\eta H_d/k`$ 且 $`\log G_1(x)=k+o(k)`$，代入即得 (3)。

## 5. 核验范围

[SparseConductor.lean](../lean/SparseConductor.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/SparseConductor.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.SparseConductor.fill | 补入一个素数后，由原尾量和附加区间质量控制新尾量 |
| BOC.SparseConductor.missing | 缺失素数造成的两个局部因子相乘 |
| BOC.SparseConductor.smallTail | 超过给定对数门槛时的尾量上界 |
| BOC.SparseConductor.ratio | 两个取正部的对数之差的上界 |

大偏差估计的应用、候选构造和区间宽度渐近式为纸面证明。没有证明上述区间本身无实零点，冻结命题未证。
