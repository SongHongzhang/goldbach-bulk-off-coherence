# 052 · 平滑一次，把交换损失降到主弧误差的量级

2026-12-14 · [题面](../README.md) · [前一篇](051-zero-window.md) · [Lean](../lean/SmoothSwap.lean)

[047](047-prime-exchange.md) 中，加入素数 $`p`$ 会引起很短的截点移动，前面却乘着约为 $`p`$ 的系数。当时先截掉一部分平移，再平衡两种误差。这次先对累计权取对称平均，直接保留全部平移。这样可以按**移动距离**计算误差。

## 1. 改进的结论

沿用 [046](046-cutoff-shift.md) 和 047 的假设。令 $`H=\log n`$、$`h=\log H`$、$`Q=\lfloor\log_2(n+2)\rfloor^2`$，$`0\le a\le1`$，$`A`$ 含 2 且 $`\sum_{p\in A}\log p\le2H`$。定义

```math
 F(A)=B_A\big(U_A(Qe^{-\kappa_A})-(1-a)W_A\big).
```

保留任意必选集，任选集仍可从任意允许的素数列中选取。存在把已选的任选部分换成初段后得到的 $`A_*`$，满足

```math
 \prod_{p\in A_*}p\le\prod_{p\in A}p,\qquad
 F(A_*)\ge F(A)-O(h^{-1/2}).
 \qquad (1)
```

同样地，在 [048 式 (3)](048-canonical-support.md) 中，若只要求处理 $`\Phi(n)\ge\delta`$，其中 $`\delta>0`$ 固定，则能得到**实际偶数** $`m`$，满足

```math
 H\le\log m\le H+O(H/h),\qquad
 \Phi(m)\ge\Phi(n)-O_\delta(h^{-1/2}).
 \qquad (2)
```

这个 $`m`$ 仍在 048 的集合 $`\mathcal C`$ 中。两条结果都不要求剩余积分估计。

## 2. 对称平均保留了加入素数的公式

记 $`E=h^{-1/2}`$，置

```math
 \overline U_A(y)=\frac12\int_{-1}^1 U_A(ye^v)\,dv .
```

在 $`F`$ 中用 $`\overline U`$ 替换 $`U`$，所得记为 $`\overline F`$。由 046 式 (4) 和 $`\kappa_A=O(1)`$，对称平均消去一次项，故 $`\overline F(A)=F(A)+O(E)`$。只在初始和结束时换回。

对任一公共集合 $`A`$，写 $`x=Qe^{-\kappa_A}`$、$`D=D_A=U_A(Q)-U_A(Q/e)`$。令

```math
 J(v)=\overline U_A(x)-\overline U_A(xe^{-v}).
```

这个函数非减，局部绝对连续，$`J(0)=0`$。在几乎处处有

```math
 J'(v)=\tfrac12\big(U_A(xe^{1-v})-U_A(xe^{-1-v})\big)
 =D+O(E(1+|v|)^2).
 \qquad (3)
```

第二步再次使用 046 式 (4)。把 046 的值估计先积分而非求导，还得到 $`J(v)=Dv+O(E(1+|v|)^2)`$。在短区间上则对 (3) 积分，这时误差会乘上区间长度。

对实数 $`r\ge3`$，置

```math
 \begin{aligned}
 z(r)&=\frac{\log r}{r(r-2)},\qquad
 a_1(r)=\frac{(r-1)^2}{r},\qquad a_2(r)=\frac{r-1}{r},\\[3pt]
 L(r)&=a_1(r)J(z(r))+a_2(r)J(z(r)+\log r),\\[3pt]
 u(r)&=\frac{(r-1)^2\log r}{r(r-2)} .
 \end{aligned}
```

因对数平均与除数分解交换，047 式 (4) 仍精确成立，即对 $`p\notin A`$ 有

```math
 \overline F(A\cup\{p\})-\overline F(A)=
 \frac{\overline F(A)-B_A L(p)}{p-2}.
 \qquad (4)
```

这里 $`L`$ 已把公共因子 $`B_A`$ 提到外面。

## 3. 什么时候可以精确比较

对 $`r\ge3`$ 一致有

```math
 L(r)=D u(r)+O(E(1+\log r)^2),\qquad
 L'(r)=D u'(r)+O\left(\frac{E(1+\log r)^2}{r}\right).
 \qquad (5)
```

导数式在几乎处处使用。确实，写 $`J(v)=Dv+e(v)`$。在 $`0\le v\le z(3)`$，(3) 给出 $`e(v)\ll Ev`$ 的绝对值界。又

```math
 z(r)\ll(\log r)/r^2,\quad
 |z'(r)|\ll(1+\log r)/r^3,\quad
 a_1'(r)=1-1/r^2,\quad a_2'(r)=1/r^2.
```

所以求导 $`a_1 e(z)`$ 时两项合计 $`O(E(1+\log r)/r^2)`$。求导 $`a_2 e(z+\log r)`$ 时，参数的导数为 $`O(1/r)`$，用 (3) 即得 (5)。在紧区间上 $`J`$ 分段线性，只有有限个折点，复合后的函数局部绝对连续，所用链式法则也可在折点之间逐段验证。

固定 $`3\le p< q`$ 为两个素数。若

```math
 D\ge C E(1+\log p)^2
 \qquad (6)
```

且绝对常数 $`C`$ 充分大，则 $`L(p)\le L(q)`$。

先看 $`q\le p^2`$。对 $`r\ge4`$ 有 $`r u'(r)\ge1/4`$。由 047 的导数公式及 $`2\log r\le r`$，只需检查

```math
 4(r-1)((r-1)(r-2)-r)-r(r-2)^2
 =3(r-4)^3+20(r-4)^2+36(r-4)+8\ge0.
```

因此在 $`[\max(p,4),p^2]`$ 上，(5)、(6) 保证 $`L`$ 非减。若 $`p=3`$，用 $`3^{32}<4^{27}`$ 得 $`u(3)< u(4)`$，再增大一次 $`C`$ 即可由 (5) 的值估计保证 $`L(3)\le L(4)`$。

若 $`q>p^2`$，由 $`J`$ 非减且在非负参数上非负，

```math
 L(q)\ge(1-p^{-2})J(2\log p).
```

这里主项相对 $`D\log p`$ 的系数超过 $`L(p)`$ 的对应系数至少 $`4/9`$，因为

```math
 2(1-p^{-2})-\frac{(p-1)^2}{p(p-2)}\ge\frac49 .
```

再次用 (5)、(6) 就足够了。这个范围完全不必估计 $`\log q`$ 引起的近似误差。

## 4. 斜率很小时只计短距离

若 (6) 不成立，直接使用非减函数 $`a_2(r)J(\log r)`$。由 (3)，

```math
 \begin{aligned}
 L(p)-L(q)
 &\le a_1(p)J(z(p))\\[3pt]
 &\quad+a_2(p)\big(J(z(p)+\log p)-J(\log p)\big)\\[3pt]
 &\le C_1 p z(p)\big(D+E(1+\log p)^2\big)\\[3pt]
 &\le C_2 E(1+\log p)^3/p.
 \end{aligned}
 \qquad (7)
```

(6) 成立时左边非正，因此 (7) 的单侧上界在两种情形都成立。按 047 第 5 节，从最大已选素数 $`q`$ 开始。若删去它不降低 $`\overline F`$，就删去。否则用 (4) 换入最小缺失的任选素数 $`p`$，损失至多为 (7) 右边除以 $`p-2`$ 再乘 $`B_A\le1`$。每个 $`p`$ 至多出现一次，总损失

```math
 \ll E\sum_{j\ge3}\frac{(1+\log j)^3}{j(j-2)}\ll E .
```

换回 $`F`$ 得到 (1)。这里保留 $`1/p`$ 以后，甚至无需用素数的稀疏性。

## 5. 还原偶数时的另一处误差

在 048 第 4 节中，设 $`k=\log h`$，令 $`g=a'/a-1\ge0`$，$`Z`$ 为补回素因子的随机对数位移。该节给出 $`0\le Z\ll k`$ 和 $`\mathbb E Z\ll kg`$。现在在 048 式 (8) 的误差中保留期望，得到

```math
 S(T_{A'}-T_A)
 \le B_A D_A\,\mathbb E Z
 +O\big(E(1+k\,\mathbb E Z)\big).
```

这是因为 $`Z^2\ll kZ`$。按 048 式 (6)，$`B_A D_A\ll Sa/k^3`$。又由固定的正下界，$`Sa\ge\delta/2`$。于是含 $`g`$ 的项至多为 $`Sa g/2`$，其余误差为 $`O(E)`$。由 048 式 (9)，换缺失因子这一阶段也只损失 $`O(E)`$。

随后用 (1)，补到实际和数的指数项损失仍为 $`O(1/h)`$，最后用 046 的平移公式。048 的入表论证不变，得到 (2)。

## 6. 核验范围

[SmoothSwap.lean](../lean/SmoothSwap.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/SmoothSwap.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.SmoothSwap.derivative | 主项导数在 4 以上的定量下界 |
| BOC.SmoothSwap.far | 远端比较中的系数差至少为 4/9 |
| BOC.SmoothSwap.stable | 在给定误差下保留导数非负 |
| BOC.SmoothSwap.short | 两个短区间增量的加权上界 |

平均、分段求导、交换求和、选取实际偶数的全过程为纸面证明。下一步将同阶误差用于 [051](051-zero-window.md) 的区间。冻结命题未证。
