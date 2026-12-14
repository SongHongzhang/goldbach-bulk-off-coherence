# 114 · 多重素数条件下的移位谱尾界

2026-12-14 · [题面](../README.md) · [路径](107-marked-paths.md) · [大值集](113-arc-norm.md) · [Lean](../lean/MultiArc.lean)

沿用 111 至 113 的符号。$`H=\log n`$、$`h=\log H`$，$`K_s`$ 为乘过 $`H`$ 的移位主弧矩阵，$`D=HA`$，$`G_s=K_s-D`$。对每个整数 $`j\ge1`$、$`2j+1\le h`$，有绝对常数 $`C`$ 使

```math
 \|D^j K_s\|_{2\to2}+
 \|G_s^j K_s\|_{2\to2}+\|G_s^j u\|_2
 \le (Cj^3)^j .\qquad (1)
```

特别地，令 $`E_T(X)`$ 为实对称矩阵 $`T`$ 在 $`|\lambda|\ge X`$ 上的谱投影，则对 $`1\le X\le h^3`$ 有

```math
 \|E_D(X)K_s\|+\|E_{G_s}(X)K_s\|+\|E_{G_s}(X)u\|
 \ll \exp(-c X^{1/3}) .\qquad (2)
```

与 [110 式 (5)](110-arc-transport.md) 相比，这里只处理移位主弧。每个固定阶的界不再随 $`n`$ 增长。以下均为纸面证明。

## 1. 为多重筛选分母

设 $`1\le k\le h`$，取 $`k`$ 个不同的整数根 $`b_i`$，$`|b_i|\le2n`$。记 $`\nu_p`$ 为它们在模 $`p`$ 下的不同类数。置

```math
 M=(C_0 k)^{12},\qquad U_0=M^3,\qquad z=L^{1/16},
 \qquad T=\prod_{p>U_0}(1-1/p)^{-(k-\nu_p)}.
```

常数 $`C_0`$ 充分大。碰撞乘积 $`T`$ 只有有限个非平凡因子。取 $`U_0\le U\le z^{1/(8k)}`$。存在对取约数封闭的平方自由分母族 $`\mathcal F`$，其成员均至多 $`z`$ 且素因子全大于 $`U`$，满足

```math
 \begin{aligned}
 r_d&\ge d^{1/5}\quad (1< d\in\mathcal F),\\[3pt]
 G:=\sum_{d\in\mathcal F}g(d)&\ge T^{-1}
 \left(\frac{c h}{k\log U}\right)^k,\qquad
 g(d)=\prod_{p\mid d}\frac{\nu_p}{p-\nu_p}.
 \end{aligned}\qquad (3)
```

这里 $`r_d`$ 是 2 模 $`d`$ 的阶。为保持起点 $`U_0`$ 对 $`k`$ 的依赖为多项式，要在 [105 第 2 节](105-power-sieve.md) 的公因子损失中分开大小素数幂。

只用 $`U< p\le z^{1/(4k)}`$。删去 $`r_p< p^{2/5}`$ 的素数，还要删去满足下式的素数

```math
 \sum_{m\le M,\ m\mid p-1}\Lambda(m)>\tfrac1{10}\log p .
```

两类删去素数的倒数和均为 $`O(1)`$。第一类见 105。第二类在 $`Y< p\le2Y`$，$`Y\ge U`$ 时倒数和至多

```math
 \frac C{(\log Y)^2}\sum_{m\le M}\frac{\Lambda(m)}{\varphi(m)}
 \ll \frac{\log M}{(\log Y)^2}.
```

确实，对 $`p=1+ml`$ 用 [003](003-energy.md) 的一维筛，变量区间长约为 $`Y/m`$，筛去至 $`(Y/m)^{1/8}`$ 且不整除 $`m`$ 的素数，得上界 $`CY/(\varphi(m)\log Y)`$，因为 $`m\le Y^{1/3}`$。再按素数幂求和，最后对二进区间求和。

对剩下素数产生的所有平方自由数按 $`g`$ 归一化，整除事件独立，概率为 $`\nu_p/p`$。总权和为 $`\prod(1-\nu_p/p)^{-1}`$。用 $`1-\nu_p/p\le(1-1/p)^{\nu_p}`$，删去素数的代价至多 $`\exp(O(k))`$，再用 Mertens 估计，总权和至少达到 (3) 右侧。且 $`\mathbb E\log d\le(\log z)/4+O(k)`$，此处 $`k`$ 由 $`U_0\le z^{1/(8k)}`$ 保证足够小。所以至少一半权重给出 $`d\le z`$。

定义剩余重合损失

```math
 B_X(d)=\sum_{\substack{p< q\le X\\pq\mid d}}
 \sum_{\substack{m>M\\m\mid p-1,\ m\mid q-1}}\Lambda(m).
```

对任意 $`e\mid d`$、$`1< e\le X`$，有 $`\log r_e\ge(2/5-1/10)\log e-B_X(d)`$。这是因为把各素数的阶相乘再改成最小公倍数时，$`m\le M`$ 的损失按每个素数各计一次已经足够。其余素数幂若出现 $`a`$ 次，损失重数 $`a-1`$ 至多为 $`\binom a2`$。

用 105 的等差数列倒数和估计和独立性，

```math
 \mathbb E B_X\ll k^2(1+\log\log X)^2
 \sum_{m>M}\Lambda(m)m^{-3/2}
 \ll k^2(1+\log\log X)^2\frac{\log M}{\sqrt M}.
```

保留对每个整数 $`i\ge0`$ 都满足 $`B_{\exp(2^{i+1})}\le 2^i/10`$ 的 $`d\le z`$。由 Markov 及 $`\sum_i(1+i)^2 2^{-i}<\infty`$，再损失的比例小于四分之一。条件对取约数封闭，在 $`2^i\le\log e\le2^{i+1}`$ 中给出所需阶下界。缩小 $`c`$ 即得 (3)。

## 2. 平方筛的单个非零系数

令 $`S\subset[1,n]\cap\mathbb Z`$ 上各个 $`\pm(x-b_i)`$ 都属于 $`P`$，各符号固定。对支撑于 $`S`$ 的 $`f`$ 及 $`0<t\le1`$，证明

```math
 \int_{\mathfrak M_n\cap\Omega_t}|S_f|^2
 \le T\left(\frac{C k^2\log(2k/t)}{H}\right)^k\|f\|_2^2 .
 \qquad (4)
```

取 $`U=U_0 t^{-4l}`$，其中 $`l`$ 如 [113 第 2 节](113-arc-norm.md)。若 $`U>z^{1/(8k)}`$，则 $`k\log(2k/t)\gg h`$，直接由 [107 式 (2)](107-marked-paths.md) 即得。否则使用 (3)。

记 $`B_p`$ 为模 $`p`$ 的禁类集合，定义

```math
 F_p(x)=1-\frac p{\nu_p}\mathbf1_{B_p}(x),\qquad
 V(x)=\sum_{d\in\mathcal F}g(d)\prod_{p\mid d}F_p(x),
 \qquad \rho(x)=V(x)^2/G .
```

局部均值为零，平方均值为 $`1/g(p)`$。因此 $`V`$ 在既约分母恰为 $`d`$ 的频率上的平方质量恰为 $`g(d)`$。在 $`S`$ 上 $`V=G`$，而 $`\rho`$ 的均值为 1。

若 $`\delta`$ 是 $`\rho`$ 的非零频率，任取其分母的一个素因子 $`p`$。在 $`V`$ 的系数自相关中，两端至少一端的分母被 $`p`$ 整除。这部分频率的平方质量至多 $`g(p)G`$，因为删去分母中的 $`p`$ 后仍在 $`\mathcal F`$。分两组用 Cauchy 得

```math
 |\widehat\rho(\delta)|\le 2\sqrt{g(p)}\ll\sqrt{k/U}.
```

非零频率之差的分母满足 113 第 2 节同一阶条件。故用该篇式 (3)，固定 $`\alpha`$ 时，落在 $`\Omega_t`$ 的 $`\alpha+\delta`$ 的权重绝对值和至多 $`C\sqrt{k/U}\,t^{-2l}\le1`$。这里沿用该篇的 [Bourgain 外部输入](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3)。所以对 Fourier 支撑在 $`\mathfrak M_n\cap\Omega_t`$ 的序列 $`a`$，有 $`\sum|a|^2\rho\le2\|a\|^2`$。由 [110 式 (2)](110-arc-transport.md) 取 $`J=V/\sqrt G`$，

```math
 G\sum_{x\in S}|a(x)|^2
 \le 2(Ckh/H)^k\|a\|_2^2 .
```

代入 (3) 再对偶即得 (4)。

在 $`0<t\le1`$ 积分，利用 $`\int_0^1(\log(1/t))^k\,dt=k!`$，得到

```math
 \int_{\mathfrak M_n}|K_n|\,|S_f|^2
 \le T(C k^3/H)^k\|f\|_2^2 .
```

故对 $`S\subset P`$ 和任意实单位向量 $`v`$，用上式和 113 的单素数估计，对带 $`|K_n|`$ 的积分用 Cauchy 得

```math
 \sum_{x\in S}|(K_sv)_x|^2
 \le CH\, T(C k^3/H)^k .\qquad (5)
```

## 3. 回到移位路径

对 $`D^j K_s v`$ 用 107 第 3 节的逐行 Cauchy。右侧按起点对 $`|K_s v|^2`$ 加权，数从该点出发的 $`m=2j`$ 步路径，每步系数有界。固定路径的 $`k`$ 个不同形式的根满足第 1 节的范围，按首次出现排序。若某步回访，形式已确定，移位至多一种。指定首次出现的位置以及回访的编号共至多 $`2^m k^{m+1-k}`$ 种。

对每个新根 $`b_i`$，取

```math
 T_i=\prod_{\substack{p>U_0\\p\mid\prod_{a< i}(b_i-b_a)}}
 (1-1/p)^{-1},\qquad T=\prod_{i=2}^k T_i .
```

固定此前路径，在新步的 $`2L`$ 种选择上平均，重复旧形式时将 $`T_i`$ 记为零。这里有 $`\mathbb E T_i\ll1`$，常数独立于 $`k`$。事实上，沿用 [108 第 1 节](108-split-spectrum.md)，对充分大的 $`s`$ 有

```math
 \Pr(T_i>s)\ll k\left(\max(U_0,e^{a s})^{-1/3}+h/H\right),\qquad T_i\ll h ,
```

其中 $`a>0`$ 足够小。因为只取 $`p>U_0`$，剥去 $`p\le e^{as}`$ 后需要在较大的截点之上发生碰撞。积分时首项至多 $`C k U_0^{-1/3}(1+\log U_0)`$，末项至多 $`C k h^2/H`$，均有界。

于是，逐个新步由后往前平均 (5) 的 $`T`$，总共付出至多 $`(CH)^{k-1}`$，包括选择步长的数目。每个固定 $`k`$ 的贡献至多

```math
 C^{m+1}k^{m+1-k} H^{k-1}H(k^3/H)^k
 \le C^{m+1}(m+1)^{3(m+1)} .
```

求和开方，固定的额外多项式因子可吸收进 $`C^j`$。这就证明了 (1) 的第一项。

展开 $`G_s^j`$，在每个 $`K_s`$ 之后切开，得到若干段 $`D^a K_s`$，最后一段若为 $`D^a u`$ 则用 [108 式 (2)](108-split-spectrum.md)。零次幂时用 113。所有 $`a`$ 之和至多 $`j`$，乘积项数至多 $`2^j`$，故有 (1) 余下两项。最后在绝对特征值至少为 $`X`$ 处除以 $`X^j`$，取 $`j=\lfloor c_1 X^{1/3}\rfloor`$，$`c_1`$ 足够小。若 $`j=0`$ 用常数界，得到 (2)。

## 4. 核验范围

[MultiArc.lean](../lean/MultiArc.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.MultiArc.loss 核验阶损失的合并，BOC.MultiArc.corr 核验按一端或另一端分组的自相关不等式，BOC.MultiArc.cost 核验路径计数的幂次，BOC.MultiArc.tail 核验几何尾界。筛法、子群定理应用、矩阵与渐近结论仍是纸面推导。

这些估计限制了移位谱的尾部，没有给出一阶符号。中心主弧 $`K_c`$ 不含 $`K_n`$，不能直接使用 (4) 的积分结论。
