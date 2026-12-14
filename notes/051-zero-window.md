# 051 · 由导子预先算出实零点排除区间

2026-12-14 · [题面](../README.md) · [前一篇](050-segment-test.md) · [Lean](../lean/ZeroWindow.lean)

[049](049-power-choice.md) 和 [050](050-segment-test.md) 从一个实零点出发，选择和数。现在交换已知量和未知量。**先给定导子、特征的奇偶性和门槛，不输入任何零点**，用有限有理运算算出一个区间宽度。冻结命题对这些区间中的实零点有必要限制。在剩余积分估计的前提下，反方向也可用同一套区间。

## 1. 结论

固定 [041](041-progression-mean.md)、[045](045-bias-criterion.md) 和 [048](048-canonical-support.md) 中足够小的同一个正有理常数 $`c_0`$。对正有理数 $`c`$、导子 $`d`$ 和 $`s\in\{-1,1\}`$，下文定义非负有理数 $`\sigma_c(d,s)`$。只需在 $`d`$ 是非主实本原特征导子时计算。定义命题 $`E(c)`$ 如下。

> 存在无穷多个不同的导子 $`d`$，各自有实本原特征 $`\xi`$ 和实零点 $`\beta`$，满足
>
> $`1-\sigma_c(d,\xi(-1))<\beta<1`$。

令 $`P_n=\mathfrak S(n)-M(n)/n+K_n`$、$`\Phi(n)=\max(0,-P_n)`$，均用上述 $`c_0`$。在扩充非负实数中有纸面等式

```math
 V:=\limsup_{2\mid n,\ n\to\infty}\Phi(n)
 =\sup\big(\{0\}\cup\{c\in\mathbb Q_{>0}:E(c)\}\big).
 \qquad (1)
```

因此有两个方向。

- 若冻结命题成立，则每个有理数 $`c>1/1152`$ 对应的区间，对所有充分大的导子都必须无实零点。这由 [041 式 (3)](041-progression-mean.md) 给出。
- 若有某个有理数 $`0< c<1/1152`$，对所有充分大的导子，上述区间都无实零点，且 [045 式 (1)](045-bias-criterion.md) 的剩余积分估计成立，则冻结命题成立。

这里没有证明区间无零点。结论还没有处理上极限恰等于临界值的情形。

## 2. 只用整数规定和数范围

写 $`H=\log m`$、$`h=\log H`$、$`l=\lfloor\log_2 m\rfloor`$、$`u=\lfloor\log_2 l\rfloor`$。令 $`H_d>e`$ 是 $`c_0 H_d/\log H_d=\log d`$ 的解，只讨论充分大的 $`d`$。先算出整数 $`L_d`$ 满足

```math
 (L_d-3)\log2 < H_d < L_d\log2.
 \qquad (2)
```

例如枚举 $`L\ge10`$，检验 $`c_0 x/\log x-\log d`$ 在 $`(L-3)\log2`$ 和 $`L\log2`$ 处的严格负号和严格正号。每轮对截至该轮的候选用越来越细的有理区间检验，首次有证据时取该轮通过的最小整数。函数在此范围严格递增，必有通过者。无需判定某个端点是否恰好等于根。正有理数的对数可将变量按 2 的幂缩放后用 $`\log((1+x)/(1-x))`$ 的幂级数及几何余项界，计算复合对数时再用单调性。

按 $`s,d`$ 使用 048 第 1 节的表和该文式 (2) 构造 $`m=m_0r^j`$，只要求该处的整数形式和以下范围，**不要求已知任何特征表项**。

```math
 L_d\le l,\qquad l^{100}\le d,\qquad u\ge2 .
 \qquad (3)
```

这些偶数构成有限集。上界约束了幂次和底数，初段素数的乘积达到上界后即可停止。无候选时返回零。下限保证 $`d\le\exp(c_0 H/h)`$。上限保证后面用模 $`d`$ 的素数定理时误差足够小。

## 3. 把平移公式改为有理运算

设 $`A`$ 为 $`m`$ 的素因子集，$`b_0=d/(d,m)`$。用 [046](046-cutoff-shift.md) 的 $`W_A,U_A,B_A,\kappa_A`$，记

```math
 Q=\lfloor\log_2(m+2)\rfloor^2,\quad
 D_2=U_A(Q)-U_A(Q/2),\quad
 \omega=\prod_{\substack{p\mid b_0\\p>2}}\frac1{p-2}.
```

$`Q`$ 用整数位长精确计算。取有理近似

```math
 \widehat B=\prod_{\substack{p\le u^4\\p\notin A}}
 \left(1-\frac1{(p-1)^2}\right),\qquad
 \left|\widehat k-\frac{\kappa_A}{\log2}\right|\le1/u.
 \qquad (4)
```

后一个数可用下法固定。给 $`\kappa_A/\log2`$ 作有理区间估计，首次区间宽度不超过 $`1/u`$ 时取其中点。为使算法确定，可以从精度级别 $`v=4`$ 开始逐次加倍，在每级把缺失素数之和及 $`\kappa_0`$ 积分都截到 $`v`$。截断部分的各项合计用误差不超过 $`1/v`$ 的有理区间包围，再加上尾项界。任何固定的合格近似规则给出的 (1) 都相同。

具体地，缺失素数尾项对 $`v\ge4`$ 可用 $`2(\log v+1)/v`$ 控制。$`\kappa_0`$ 的积分尾项可用 $`2(\log v+1)/(\pi^2 v)`$ 控制。截下的积分只需在 $`[1,v]`$ 上计算后乘 2。被积函数 $`(\sin(\pi z)/(\pi z))^2\log z`$ 在此区间的导数绝对值小于 10，故等分求积有显式误差界。$`\pi`$ 和正弦可用反正切交错级数和泰勒余项界做有理逼近。

设

```math
 A_*=\widehat B W_A\omega,\qquad
 C_* = c+\widehat B\big(W_A-U_A(Q)+\widehat k D_2\big).
 \qquad (5)
```

对每个整数 $`1\le t\le u^4`$，令 $`\tau_t=t/(2lu^3)`$。保留满足下列有理数比较的 $`\tau_t`$。

```math
 C_*\le0
 \quad\lor\quad
 \big(C_*>0\ \land\ C_*^{u^3}2^t< A_*^{u^3}\big).
 \qquad (6)
```

将所有允许的 $`m`$、$`t`$ 保留下来的数和 0 一起取最大值，就得到 $`\sigma_c(d,s)`$。它随 $`c`$ 非增。算法只要求有限，范围可能极大，并未据此进行大导子穷举。

## 4. 网格误差与严格端点

设 $`S=S_A`$，对 $`z\ge0`$ 定义

```math
 F_m(z)=S\left(\omega e^{-2zH}-
 \Pr(V_A>Qe^{-\kappa_A})\right).
```

有一致的近似

```math
 F_m(\tau_t)-c=A_*\,2^{-t/u^3}-C_*+O(h^{-1/2}).
 \qquad (7)
```

由 046 式 (4)，$`D_2=(\log2)D_A+O(h^{-1/2})`$，故

```math
 U_A(Qe^{-\kappa_A})=U_A(Q)-\widehat k D_2+O(h^{-1/2}).
```

这里 $`D_A\ll1`$、$`u\asymp h`$。换成 $`\widehat B`$ 的误差为 $`O(W_A/u^4)=O(h^{-3})`$。又 $`0\le H-l\log2<\log2`$，所以 $`|2\tau_t H-(t/u^3)\log2|\ll u/l`$。指数项的总误差为 $`O(hu/l)`$。合并得 (7)。右边的主项严格为正恰好等价于 (6)。

若 $`0\le z`$ 且 $`zH=O(\log h)`$，则对充分大的 $`m`$ 可取

```math
 t=\lfloor2lu^3z\rfloor+1\le u^4,\qquad
 z<\tau_t\le z+\frac1{2lu^3}.
```

此时 $`0\le F_m(z)-F_m(\tau_t)\le2S H(\tau_t-z)\ll h^{-2}`$。即使 $`z`$ 恰是网格点也严格前进一步。这样在反推 $`E(c)`$ 时仍得到开区间。

## 5. 区间内的实零点给出下界

假设 $`E(c)`$ 成立，写 $`z=1-\beta`$。按定义有一个满足 (3) 的 $`m`$ 及一个通过 (6) 的 $`\tau_t>z`$。由于 $`F_m`$ 非增，(7) 给出 $`F_m(z)\ge c-O(h^{-1/2})`$。从而 $`Se^{-2zH}\ge c/2`$，结合 $`S\ll h`$ 得

```math
 zH\le\tfrac12\log h+O_c(1),\qquad
 z\log d\ll_c(\log h)/h.
```

由 (2)、(3)，可按 048 第 5 节用 [定量 Linnik 定理 2(ii)](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/) 验证 $`\xi`$ 在 [036 的表](036-arc-list.md) 中。具体地，$`P=(m/2)^{1/100}`$ 满足 $`\log P/\log d\gg h`$。模数误差项 $`(\log d)^2/d\ll H^{-10}`$ 由 $`d\ge l^{100}`$ 及函数最终递减得到，另一误差由 $`z\log d=o(1)`$ 得到。乘特征求和后，素数对数权区间和的主项模长 $`\gg_c P/h`$，而未入表只允许 $`O(PH^{-169})`$。

由 [038](038-arc-exception.md) 的唯一性和 046 式 (3)，$`-P_m=F_m(z)+O(h^{-1/2})`$。随 $`d`$ 趋于无穷，$`m`$ 也趋于无穷，故 $`V\ge c`$。

## 6. 超过门槛必有区间内的实零点

反向从 $`V>c`$ 出发。取固定 $`\delta>0`$ 使 $`V>c+3\delta`$。由 048 式 (4)，存在一列该文的偶数 $`n`$ 趋于无穷，$`\Phi(n)>c+2\delta`$。它们各自具有小导子表项，$`d`$ 超过 $`\log n`$ 的任意固定次幂，$`z=1-\beta`$ 满足 $`z\log n\le\log\log\log n`$。由 046 已有 $`F_n(z)>c+\delta`$。

此时 $`\log n\ge H_d`$，但二进制位长可能还略低于 (3)。保留同一底数、素数集与补足素数 $`r`$，将 $`n`$ 乘以使 $`m\ge2^{L_d}`$ 的最小非负次幂 $`r^j`$。由 (2)，

```math
 0\le\log m-\log n\le3\log2+\log r.
```

所以 $`\log m\sim\log n`$，(3) 的上限也成立。由 048 第 5 节，分母上限只会增大，指数项损失为 $`O(1/h)`$。于是 $`F_m(z)>c+\delta/2`$ 且 $`zH=O(\log h)`$。用第 4 节严格大于 $`z`$ 的网格点，(7) 保证它通过 (6)。故

```math
 0< z<\tau_t\le\sigma_c(d,\xi(-1)).
```

导子趋于无穷，得到 $`E(c)`$。合并上节即证明 (1)。此方向在补足后只计算 $`F_m(z)`$，无需另行假设该零点已在新表内。

## 7. 核验范围

[ZeroWindow.lean](../lean/ZeroWindow.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ZeroWindow.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ZeroWindow.integerTest | 正根满足幂等式时，严格比较等价于 (6)，包括非正门槛 |
| BOC.ZeroWindow.next | 严格向右取网格点，核对取值范围和步长 |
| BOC.ZeroWindow.gridLoss | 指数项在相邻网格内的损失 |
| BOC.ZeroWindow.left | 从通过检验的右端点转移到更小的零点距离 |

有限计算的构造、近似误差、特征入表和上极限公式均为纸面证明。没有假设实零点必定存在。冻结命题未证。
