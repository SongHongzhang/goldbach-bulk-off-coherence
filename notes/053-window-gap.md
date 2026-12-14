# 053 · 题面常数两侧的实零点区间只差多宽

2026-12-14 · [题面](../README.md) · [前一篇](052-smooth-swap.md) · [Lean](../lean/WindowGap.lean)

[051](051-zero-window.md) 用固定有理门槛定义实零点区间。这里让门槛从两侧逐渐靠近题面常数，估计必要条件和条件充分判据之间的距离。需要同时跟踪等差数列平均、素数交换、取整和网格误差。

## 1. 两个由导子规定的区间

固定 $`C=1/1152`$。沿用 051 的同一个 $`c_0`$ 和有限计算规则。对每个候选偶数 $`m`$，写 $`l=\lfloor\log_2 m\rfloor`$、$`u=\lfloor\log_2 l\rfloor`$。给定正整数 $`M`$，把 051 式 (5) 中的 $`c`$ 分别改为

```math
 c_+(u)=C+\frac{M}{\lceil\sqrt u\rceil},\qquad
 c_-(u)=\max\left(\frac C2,C-\frac{M}{\lceil\sqrt u\rceil}\right).
 \qquad (1)
```

依次得到 $`\sigma_+(d,s)`$、$`\sigma_-(d,s)`$，省略对 $`M`$ 的依赖。门槛越高，区间越窄。每个实本原特征 $`\xi`$ 取 $`s=\xi(-1)`$，检验开区间 $`(1-\sigma_\pm(d,s),1)`$ 中的实零点。

以下均为纸面结论。对每个足够大的固定 $`M`$ 有

- **必要条件。** 若冻结命题成立，那么所有充分大导子的较窄区间都无实零点。
- **有条件的充分判据。** 若 [045 式 (1)](045-bias-criterion.md) 的剩余积分估计成立，且所有充分大导子的较宽区间都无实零点，则冻结命题成立。此处 $`M`$ 的充分大要求可以依赖积分估计的隐含常数。
- **宽度之差。** 对所有充分大导子，一致地有

```math
 0\le\sigma_-(d,s)-\sigma_+(d,s)
 \ll_M\frac1{\log d\,(\log\log d)^{3/2}} .
 \qquad (2)
```

两宽度本身均为 $`O((\log\log\log d)/(\log d\,\log\log d))`$。式 (2) 是绝对误差界，不保证相对误差很小。某些导子的宽度可以为零。

## 2. 定量化等差数列平均

记 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$。使用 [041](041-progression-mean.md) 的

```math
 z=H/h^3,\quad D=\mathrm{lcm}\left(d,\prod_{p\le z}p\right),\quad
 \mathcal A=\{m\in[n,2n]\cap\mathbb Z:m\equiv n\bmod D\}.
```

没有小导子表项时取 $`d=1`$。令 $`P_n=\mathfrak S(n)-M(n)/n+K_n`$，此处 $`M(n)`$ 是主弧项。$`J(m)`$ 是题面实部。下式不需要剩余积分估计。

```math
 P_n\ge W_n\frac{\sum_{m\in\mathcal A}J(m)}
                         {\sum_{m\in\mathcal A}m}
 -O(h^{-1/2}),\qquad
 W_n=\frac{\mathfrak S(n)}{\mathfrak S_D(n)}
 =1+O(k/h).
 \qquad (3)
```

逐项核对 041 中趋于零的量。

1. 该文式 (7) 的单位类计数误差为 $`O(hH^{-1/2})`$，其余端点、非单位和一阶特征项在此范围内更小。式 (8) 中外部素数引起的误差为 $`O(h/z+hHD/n)`$，使用该文的整除频率估计和 $`\sum_{p\le3n}1/p\ll H`$ 即可。
2. 式 (9) 中用 [045 第 2 节](045-bias-criterion.md) 的移位主弧平均误差 $`O(1/h)`$，以及 [007 的小截断界](007-clip.md)。移位长度相差有界，按 $`R(v)/v\ll h`$ 处理后，式 (9) 的余项除以 $`n`$ 为 $`O(1/h)`$。以上步骤均在调用 045 的积分假设之前。
3. 对移位 $`v=n\pm2^i`$ 的例外修正，若 $`d/(d,v)\ge H^{26}`$ 则逐项为 $`O(hH^{-13})`$。若 $`d>1`$，其余移位由 041 第 4 节的间距估计占比 $`o(1/h)`$。修正绝对值至多为 $`\mathfrak S_D(v)\le v/\varphi(v)`$。由 045 式 (4)，这个上界在移位上的二阶矩一致有界，故 Cauchy–Schwarz 给出 $`o(h^{-1/2})`$ 的平均代价。无表项时无需此步。
4. 式 (10) 中，改分母上限及积分限的误差为 $`O(h/H)`$。零周期和部分分部求和后至多 $`O(DQ^3/n)`$，其中 $`Q=\lfloor\log_2(n+2)\rfloor^2`$。[001 第 2 节](001-multiples-of-six.md) 的素数和误差 $`O(n/H^{12})`$ 乘以另一端的 $`O(n)`$ 与弧长 $`O(Q^2/n)`$ 后，除以 $`n`$ 得 $`O(H^{-8})`$。
5. 041 第 6 节省略的中心素因子中，$`z< p\le H`$ 的倒数和为 $`O(k/h)`$，由 [Mertens 公式](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 得到。超过 $`H`$ 的中心素因子倒数和至多为 $`1/h`$。所以该节的乘积 $`V`$ 等于 $`1+O(k/h)`$。式 (12) 的有界误差只在附加因子大于 1 时支付，故代价 $`O(k/h)`$。其余含外部不整除素数的项及把 $`V`$ 改为 $`W_n`$ 的代价合计 $`O(h/z)`$。

因为 $`k/h=o(h^{-1/2})`$，这些估计给出 (3)。特别地，若冻结命题成立，便有

```math
 -P_n\le C+O(h^{-1/2}).
 \qquad (4)
```

这里 $`W_n`$ 只乘在常数下界上。

## 3. 两个方向如何保留门槛的余量

在本节单独使用 $`m`$ 时，令 $`H_m=\log m`$、$`h_m=\log H_m`$。有 $`u\sim h_m/\log 2`$。记 $`F_m(z_0)`$ 为 051 第 4 节的表达式，$`z_0=1-\beta`$。

**较窄的区间。** 若有实零点命中 $`\sigma_+`$，由 051 式 (7) 和指数项单调性，有一个候选 $`m`$ 满足

```math
 F_m(z_0)\ge C+\frac M{\lceil\sqrt u\rceil}
 -O(h_m^{-1/2}).
```

右边最终至少为 $`C/2`$，因此 051 第 5 节保证该特征入表，且 $`-P_m=F_m(z_0)+O(h_m^{-1/2})`$。这里的误差常数与 $`M`$ 无关。若冻结命题成立，用 (4) 得 $`M\ll1`$。于是选定足够大的 $`M`$ 后，不能有任意大的导子命中。

**较宽的区间。** 假设剩余积分估计成立，且有一列趋于无穷的偶数违反冻结不等式。由 045 式 (5)，沿这列有 $`-P_n\ge C-O(h^{-1/2})`$。取 [052 式 (2)](052-smooth-swap.md) 的 $`\delta=C/2`$，得到 [048](048-canonical-support.md) 的实际偶数，保留同一特征和零点。再按 051 第 6 节补足位长下限，得到满足该文式 (3) 的候选 $`m`$。补足损失 $`O(1/h)`$，$`h_m\sim h`$，所以

```math
 F_m(z_0)\ge C-O(h_m^{-1/2}),\qquad
 z_0 H_m=O(\log h_m).
```

按 051 第 4 节选择严格在 $`z_0`$ 右边的相邻网格点。移动的误差 $`O(h_m^{-2})`$，有理检验的误差 $`O(h_m^{-1/2})`$。取足够大的固定 $`M`$，门槛 $`c_-(u)`$ 最终严格低于该网格上的检验值。故 $`z_0<\sigma_-(d,s)`$。导子趋于无穷，与较宽区间最终无实零点矛盾。

这个证明允许显式负偏差的上极限等于 $`C`$，代价是需要知道较宽区间内的实零点情况。

## 4. 比较两个有理网格

对固定的 $`m`$，将 051 式 (5) 的 $`C_*`$ 写成 $`c_\pm(u)+b_m`$，分别记为 $`C_\pm^*`$。由 051 第 4 节的平移近似及尾概率非负，

```math
 b_m=S_A\Pr(V_A>Qe^{-\kappa_A})+O(h_m^{-1/2}).
```

故最终 $`C_+^*\ge C_-^*\ge C/3`$。由 051 式 (6)，整数 $`1\le t\le u^4`$ 通过比较恰好要求

```math
 t< X_\pm,\qquad
 X_\pm=\frac{u^3}{\log 2}\log\left(\frac{A_*}{C_\pm^*}\right).
```

这只用于估计宽度，实际比较仍可用整数次幂。令 $`t_\pm`$ 是最大通过下标，空时取零。若 $`t_->t_+`$，则 $`t_-< X_-`$ 且 $`t_++1\ge X_+`$。因此始终有

```math
 0\le t_--t_+\le X_--X_++1
 \le\frac{u^3}{\log2}\frac{C_+^*-C_-^*}{C_-^*}+1
 \ll_M u^{5/2}.
```

除以 $`2lu^3`$ 得到这个 $`m`$ 的宽度差为 $`O_M(1/(l\sqrt u))`$。两个最大值的差不超过各项差的最大值。由 051 式 (2)、(3)，

```math
 l\gg\log d\,\log\log d,\qquad u\gg\log\log d,
```

从而得到 (2)。同理，$`A_*\ll u`$ 给出宽度本身为 $`O((\log u)/l)`$。函数 $`(\log\log x)/x`$ 最终递减，代入 $`l`$ 的下限即可。

## 5. 核验范围

[WindowGap.lean](../lean/WindowGap.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/WindowGap.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.WindowGap.logRatio | 正下界以上的对数比值估计 |
| BOC.WindowGap.lastPass | 严格比较下的最大网格下标差，包括未通过和到达上限 |
| BOC.WindowGap.maxGap | 两个有限最大值之差的上界 |
| BOC.WindowGap.mean | 从平均常数下界转到单点表达式 |
| BOC.WindowGap.transfer | 核对三个误差和总余量的归约方向 |

等差平均误差、两条区间结论和渐近宽度为纸面证明。剩余积分和实零点排除依然未证。冻结命题未证。
