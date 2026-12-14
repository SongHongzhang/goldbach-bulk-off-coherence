# 136 · 整个近极值集合上的真实积分

2026-12-14 · [题面](../README.md) · [差额](130-peak-loss.md) · [计数](133-peak-count.md) · [数列均方](135-mod-square.md) · [Lean](../lean/PeakCover.lean)

假设 Dirichlet GRH。[133](133-peak-count.md) 对真实积分的结论可以去掉 $`\delta>\log(8/5)`$ 的限制。关键是按小素因子集合分别使用均方，并把选择这些素因子的代价保留到求和的最后一步。

沿用 133 的 $`H=\log X,\ h=\log H,\ b=q_0+C_T`$ 和

```math
 \begin{aligned}
 \Delta(n)&=U_{B_{\log n}}(Q_n)-2C_2-([K_c]-[K_s]),\\[3pt]
 \mathcal N_\delta&=\{X< n\le2X:2\mid n,\ \Delta(n)\le\delta\},\\[3pt]
 a&=e^{-\delta},\qquad k=b\delta+\delta^2,\qquad
 z=a\exp(k/h),\qquad M=(1-z)H .
 \end{aligned}
```

固定 $`D>0`$。以下常数只依赖 $`D`$。对 $`0\le\delta\le D`$ 一致有

```math
 \#\{n\in\mathcal N_\delta:J(n)<0\}
 \le \exp\left(M/2+O_D(H/h^2)\right).\qquad (1)
```

存在足够大的常数 $`C_D`$，当 $`C_D/h^2\le\delta\le D`$ 时，$`\log|\mathcal N_\delta|=M+O_D(H/h^2)`$，且除去至多 $`O_D(\exp(-H/h^2))`$ 的比例外，

```math
 \frac{J(n)}n=e^\gamma(h-\delta+k/h)
       -U_{B_{\log n}}(Q_n)+\delta+O_D(h^{-2}).\qquad (2)
```

特别地，对任意**固定** $`\delta>0`$，实际违反题面下界的数目至多是 $`|\mathcal N_\delta|^{1/2+o(1)}`$。这个指数只用于 (1) 的符号判定。式 (2) 还涉及族内素因子分布，给出的例外比例不同。

## 1. 对整个集合保留选择代价

写 $`Y=Hh^2,\ A=\{p\le Y:p\mid n\},\ W_A=\prod_{p\in A}p`$。在 133 的权 $`w(p)`$ 中取固定分界 $`\eta=e^{-D}/8`$。令 $`I=B_{zH}`$，并记

```math
 \lambda=\frac{\log(zH)}{w(zH)},\qquad
 g(p)=|\log p-\lambda w(p)|,\qquad
 G(A)=\sum_{p\in A\triangle I}g(p).
```

对所有合格 $`n`$，133 式 (4) 和其后的乘积估计给出

```math
 \begin{aligned}
 \log W_A&\ge zH+\lambda(\delta-\Delta(n))+G(A)-O_D(H/h^2),\\[3pt]
 \sum_{A\subseteq B_Y}e^{-G(A)/2}
 &=\prod_{p\le Y}(1+e^{-g(p)/2})\le\exp(O_D(H/h^2)).
 \end{aligned}\qquad (3)
```

核对一致性。由 [130](130-peak-loss.md)，缺失量 $`r`$ 一致有界。$`z`$ 在 $`[e^{-D}/2,1]`$ 内，$`\lambda\asymp_D H`$。小于 $`\eta H`$ 的素数满足 $`g(p)\gg_D Hh/p`$，且 $`\log p-\lambda w(p)<0`$。在 $`[\eta H,2H]`$ 上，后一个差的导数至少为常数乘 $`h/H`$。对 $`p>2H`$，$`g(p)\gg_D h`$。所以 133 中按宽 $`H/h`$ 分段的几何求和一致。计算 $`W(I)`$ 的积分只需 $`-\log z`$ 在有界非负区间，误差仍为 $`O_D(h^{-2})`$。这些步骤都不需要 $`1-z`$ 有固定正下界。

## 2. 数列均方按平方根权合并

令 $`E(v)=R(v)/v-\mathfrak S(v)`$，$`R`$ 与 [135](135-mod-square.md) 相同。固定一个实际出现的 $`A`$。合格整数仅是 $`W_A`$ 的倍数中的一部分。对平方和可直接放宽到全部倍数，保留同一个移位算子。由 135 式 (5)，

```math
 \sum_{\substack{n\in\mathcal N_\delta\\A(n)=A}}
 |E(n)-AE(n)|^2\ll H^3\sqrt{X/W_A}.
```

这里 $`AE(n)`$ 表示二次幂对称平均，与素数集合 $`A(n)`$ 无关。若 $`X/W_A<4`$，因 $`W_A\le2X`$，全数列只有有界项，逐点 $`E\ll h`$ 也给出此界。因此无需截去大模数。由 (3)，

```math
 \begin{aligned}
 \sum_{n\in\mathcal N_\delta}|E(n)-AE(n)|^2
 &\ll H^3\exp\left(M/2+O_D(H/h^2)\right)
       \sum_{A\subseteq B_Y}e^{-G(A)/2}\\[3pt]
 &\le\exp\left(M/2+O_D(H/h^2)\right).
 \end{aligned}\qquad (4)
```

这里可把阈值等号处全部包括进来。没有把任一算术平均当作条件平均使用。

所有合格点都满足 $`\mathfrak S(n)\ge e^\gamma h-O_D(1)`$，由 $`r=O_D(1)`$ 及 [132](132-ratio-edge.md) 的 Mertens 乘积即得。由 [129 第 2 节](129-arc-peak.md) 的中心上界，$`[K_c]\le(3-2\log2)h+O(1)`$。故 135 第 5 节的公式表明，若 $`J(n)<0`$，则 $`|E(n)-AE(n)|\gg h`$。这证明了 (1)。同样由 (4)，若把例外条件改成 $`|E(n)-AE(n)|>h^{-2}`$，项数仍满足 (1) 的上界。

## 3. 当阈值随尺度缩小时

取 133 第 2 节的 $`z_+=z\exp(C/h^2)`$，先固定充分大的 $`C`$，再取 $`C_D`$ 足够大。对 $`\delta\ge C_D/h^2`$，有 $`1-z_+\gg_D\delta`$。133 的积分估计和充分条件于是给出

```math
 |\mathcal N_\delta|\ge\exp(M-O_D(H/h^2)).
```

上界用 (3) 和每组 $`2X/W_A`$ 的计数界。仍用 (3)，在 $`G(A)+\lambda(\delta-\Delta(n))>C' H/h^2`$ 的部分多取出因子 $`\exp(-C'H/(2h^2))`$。取充分大的 $`C'`$，除去 $`O_D(\exp(-H/h^2))`$ 的比例后有

```math
 G(A)\ll_D H/h^2,\qquad \Delta(n)=\delta+O_D(h^{-2}).
 \qquad (5)
```

因 $`M\gg_D\delta H`$，可增大 $`C_D`$ 使 (4) 中超过 $`h^{-2}`$ 阈值的例外也在这一比例内。

为避免在 $`z\to1`$ 时丢掉一致性，以下保留 $`r-s`$，不单独估计新增量 $`s`$ 是否达到 $`O(h^{-2})`$。按 133 以 $`H`$ 划分缺失和新增素数。由 (5)，小于 $`\eta H`$ 的缺失量 $`h\sum1/p`$ 为 $`O_D(h^{-2})`$。大于 $`Y`$ 的新增量也为 $`O(h^{-2})`$，由整除素数的对数预算即得。133 第 1 节的双侧估计给出

```math
 \delta=r-s+\sum_{\eta H\le p\le Y}
 (\mathbf1_{p\le H}-\mathbf1_{p\in A})\frac{b-\log(p/H)}p+O_D(h^{-2}).
```

将修正和中的 $`A`$ 改为 $`I`$。在 $`[\eta H,2H]`$ 内，距截点至多 $`H/h`$ 的素数共 $`O_D(H/h^2)`$ 个，其余差异素数也至多这么多，因为每个 $`g(p)\gg_D1`$。在 $`(2H,Y]`$ 内，差异素数至多 $`O_D(H/h^3)`$ 个。每个改动花费至多 $`O_D(1/H)`$。因此修正和等于

```math
 \int_{\log z}^0\frac{b-u}{h+u}\,du+O_D(h^{-2})
 =\frac{b\delta+\delta^2/2}h+O_D(h^{-2}).
```

以所有 $`p\le H`$ 整除为基准，奇异级数的对数改变量为 $`-(r-s)/h+O_D(h^{-3})`$。小于 $`\eta H`$ 的误差使用上述缺失量，其余由 $`\sum_{p\ge\eta H}p^{-2}\ll_D1/H`$ 控制。将指数展开到二次得到

```math
 \mathfrak S(n)=e^\gamma(h-\delta+k/h)+O_D(h^{-2}).
```

由 133 第 5 节的乘法阶估计，$`A\mathfrak S=2C_2+O_D(h^{-2})`$。该处只需要小于 $`\eta H`$ 的缺失量界和每个移位的对数预算，不用 $`1-z`$ 的下界。最后从 [001](001-multiples-of-six.md) 的恒等式出发，截平损失为 $`O(1/H)`$，用 (5) 及 $`|E(n)-AE(n)|\le h^{-2}`$ 即得 (2)。

## 4. 核验范围

[PeakCover.lean](../lean/PeakCover.lean) 在 [009](009-marks.md) 的环境严格通过，仅标准三公理。BOC.PeakCover.weightedCover 核验按标签合并有限和，halfCost、tilt 核验半指数代价与子集求和，ratio 核验例外比例比较，second 核验含符号的二阶代换。其余为纸面分析，未用 Zhou 等的外部均方定理。

特别靠近上界时，(1) 的误差仍可能大于主指数。即使固定阈值，一个指定的偶数仍可能在例外集中。原题未证。
