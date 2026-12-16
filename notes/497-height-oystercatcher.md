# 497 · 共同旋转的取值门槛，两表相减比单表更低

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightOystercatcher.lean)

以下限于 [496](496-height-curlew.md) 的稀疏族好对。以 $`I`$ 为内部轴，$`B(z)=\sum_{p\in I}2z_p/p,\ \lambda=B(\mathbf1)`$，令

```math
 F_t(z)=\frac{H^2}{n}\Delta_t P_v(z),\qquad t=n,m.
```

分别考虑 $`F=F_n`$ 和 $`F=F_n-F_m`$。后一种要求两表同一赋值。目标是读出实常数 $`F(0)`$。输入为单位相位向量 $`z`$，允许 $`l`$ 个共同旋转与复权

```math
 L F(z)=\sum_{i=1}^l w_i F(u_i z),\qquad |u_i|=1,\quad\sum_i w_i=1.
```

节点和权可依赖全部系数，先于 $`z`$ 选定。记 $`E_\pm=\sup_{|z_p|=1}\pm\Re(LF(z)-F(0))`$，并置

```math
 A=\begin{cases}h&\text{单表},\\ \eta h&\text{两表差}.\end{cases}
```

对 $`1\le l\le20h`$，两种方向分别满足

```math
 \boxed{\inf_L E_\pm\asymp A\frac{\lambda^l}{l!}.} \qquad (1)
```

上界用等距根平均，一套方案同时给出两侧。下界对任意复权成立。若把 $`P_v`$ 换成 [495](495-height-noddy.md) 的实际外部符号评价 $`T_v`$，目标仍取原来的 $`F(0)`$，则在该篇的好事件上，(1) 上下界各允许加减 $`O(H^{-1})`$。

## 1. 两表差也保留逐阶下界

记 $`\sigma_t=\mathfrak S(t)-A_t((v/t)\mathfrak S(v))`$。由 [493 第 2 节](493-height-brambling.md) 中的乘法阶及整除对称差估计，

```math
 \sigma_n\asymp h,\qquad
 \sigma_n-\frac mn\sigma_m
 =\frac sn\sigma_n+O(H^{-1/3})\asymp\eta h.
```

第一式用 $`W\mid n`$ 和移位平均有界。令 $`a`$ 分别为这两个左边。由 496 式 (1) 得

```math
 \|[F-a\exp(B)]_j\|_1\ll H^{-3/5}\lambda^j/j!,
 \qquad j\le20h.
```

所以 $`F(w\mathbf1)`$ 的 $`j`$ 次系数 $`D_j\asymp A\lambda^j/j!`$，且多变量系数绝对和也有同阶上界。为使 (1) 在整个次数范围均有效，补充核对更高次的尾。到 $`40h`$ 为止，496 的证明逐字延伸，只需将其中候选次数限制从 $`21h`$ 改为 $`41h`$、$`\exp(90h^2)`$ 换为 $`\exp(180h^2)`$，仍符合 495 的筛。更大的次数直接按 [473](473-height-bunting.md) 的筛计到 $`J=\lceil100 h\log h\rceil`$，最大模数 $`\exp(O(h^2\log h))=n^{o(1)}`$，使用 [495 第 1 节](495-height-noddy.md) 相同的长度论证。每次上界 $`O(h(\lambda+O(1/R))^j/j!)`$。这段总和从 $`40h`$ 起，即使比两表差多付 $`1/\eta`$，仍为 $`o(A\lambda^l/l!)`$，由 Stirling 公式即得。次数超过 $`J`$ 的总和用 [494](494-height-woodcock.md) 的稀有行界，为 $`O(H^3 2^{-J/2})=o(A\lambda^l/l!)`$。故等距根只保留正次数中的 $`l`$ 的倍数，得到上界。

## 2. 节点多项式给出下界

写 $`b_j=\sum_i w_i u_i^j`$，$`b_0=1`$。从消去节点的多项式

```math
 \prod_{i=1}^l(1-X/u_i)=\sum_{j=0}^l c_j X^j
```

得到 $`\sum_j c_j b_j=0`$，故 $`1\le\sum_{j=1}^l\binom lj|b_j|`$。

只取 $`z=w\mathbf1,\ |w|=1`$。实误差均值为零，第 $`j>0`$ 个 Fourier 系数为 $`D_j b_j/2`$。它的模对两种方向都不超过 $`E_\pm`$，因为从所选方向的上界减去对应的实函数，所得非负且均值就是该上界。因此

```math
 1\ll \frac{E_\pm}A\sum_{j=1}^l\binom lj\frac{j!}{\lambda^j}
 \le\frac{E_\pm}A\frac{l!}{\lambda^l}\exp(\lambda).
```

这证明 (1)。对实际外部评价，先于旋转取系数，由 495 式 (1) 每个 $`D_j`$ 变化 $`O(H^{-1})`$。若右端尺度比 $`H^{-1}`$ 大到一定倍数，前 $`l`$ 个正次系数仍保留同阶下界，因为 $`\lambda`$ 有上下正常数界且相邻比递减。均值只变化 $`O(H^{-1})`$，归一权和使这一点与总变差无关。若尺度更小，均值本身就给出允许误差内的下界。上界只用非负等权，直接用 495 即可。

## 3. 单表与双表的不同门槛

令 $`l\to\infty`$ 且 $`l\le20h`$。要使一致误差为 $`o(\eta)`$，单表和两表差分别等价于

```math
 h\lambda^l/l!=o(\eta),\qquad h\lambda^l/l!=o(1).
```

由 Stirling 公式，各自的首阶临界位置是

```math
 \frac{h}{4\log h},\qquad \frac{\log h}{\log\log h}.
```

意即固定比例高于临界即可，固定比例低于则不够。临界附近须用阶乘判据。读出的 $`F(0)`$ 与相应真实计数按 $`n`$ 归一后的差为 $`o(\eta)`$，见 [485](485-height-bustard.md)。

这里要求对所有起始相位一致。允许逐轴各自旋转，或者只需某个起始相位成功，都不能由上述下界否定。下一步把标量节点改为每轴独立的相位向量，检查一侧下界还能保留多少。

Lean 核验节点递推、阶乘匹配、单侧 Fourier 界的有限形式及误差。解析估计、抽样与渐近为纸面证明。
