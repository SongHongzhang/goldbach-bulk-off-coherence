# 113 · 余弦大值集上的平方筛和移位算子范数

2026-12-14 · [题面](../README.md) · [分母筛选](105-power-sieve.md) · [平方筛](109-block-sieve.md) · [孤立点](112-isolated.md) · [Lean](../lean/ArcNorm.lean)

沿用 111、112 的记号。$`K_n(\alpha)`$ 是余弦平均，$`K_s`$ 是主弧上带这个乘子的矩阵，已乘 $`H=\log n`$。令 $`h=\log H`$，$`A=D/H`$。本篇纸面结论为

```math
 \|A\|_{2\to2}\ll 1/h,\qquad
 \|K_s\|_{2\to2}\ll 1,\qquad
 \|G_s^2u\|_2\ll1 .\qquad (1)
```

第一项去掉了 109 中的 $`(\log h)^{1-1/m}`$。第二项把 111 的常数界推广到任意单位向量。关键是在同一个大值集里，筛权引入的非零平移只有很少几个能与给定的频率同时出现。

## 1. 两个限制估计

写 $`S_f(\alpha)=\sum_{x\in P}f(x)e(x\alpha)`$。取 $`0<t\le1`$，$`\Omega_t=\{\alpha:|K_n(\alpha)|\ge t\}`$，有

```math
 \begin{aligned}
 \int_{\Omega_t}|S_f|^2 &\ll\frac{\log(2/t)}h\|f\|_2^2,\\[3pt]
 \int_{\mathfrak M_n\cap\Omega_t}|S_f|^2
 &\ll\frac{\log(2/t)}H\|f\|_2^2 .
 \end{aligned}\qquad (2)
```

若 $`t<L^{-\lambda}`$，$`\lambda>0`$ 是下文选取的小常数，直接用 Parseval 及 [107 式 (2)](107-marked-paths.md) 的单素数版即可，因为 $`\log L\asymp h`$。下面只看其余范围。

取 $`z=L^{1/16}`$，参数 $`U`$ 在足够大的绝对常数和 $`z^{1/8}`$ 之间。沿用 [105 第 2 节](105-power-sieve.md) 的分母条件，只取素因子都大于 $`U`$ 的平方自由整数 $`d\le z`$，包括 1。要求每个非平凡约数 $`e`$ 上 2 的阶 $`r_e\ge e^{1/5}`$。置

```math
 V(x)=\sum_{d}\frac{\mu(d)c_d(x)}{\varphi(d)},\qquad
 G=\sum_d\frac1{\varphi(d)}\asymp\frac h{\log U},
 \qquad \rho=V^2/G.
```

这里 $`c_d`$ 是 Ramanujan 和。为看出比较常数一致，先只用 $`U< p\le z^{1/4}`$ 的素数做完整乘积。按权重归一化，$`\log d`$ 期望至多 $`(\log z)/4+O(1)`$，故至少一半权重落在范围内。补入其他合格素因子后，在所有 $`d\le z`$ 的初始样本上，整除概率仍至多 $`1/\varphi(s)`$，这里 $`s`$ 为指定的平方自由因子。所以 105 的坏约数概率估计仍可用，取 $`U`$ 超过该篇固定门槛即可。全乘积上界也由 Mertens 给出。

在 $`P`$ 上 $`V=G`$。$`\rho`$ 的常数项是 1，记非零频率集为 $`\mathcal D`$。若 $`\delta\in\mathcal D`$ 的既约分母为 $`q`$，由 [105 式 (3)](105-power-sieve.md) 的展开，有

```math
 U< q\le z^2,\qquad
 |\widehat\rho(\delta)|\ll 3^{\omega(q)}/\varphi(q)\ll U^{-1/2}.
```

展开时取常数的公共部分权重和至多是完整乘积 $`O(G)`$。最后一个界也可直接逐素数使用 $`3/(p-1)\le p^{-1/2}`$。

## 2. 限制非零平移的数目

存在固定正整数 $`l`$，使任意实 $`\alpha`$ 都有

```math
 \sum_{\delta\in\mathcal D}|K_n(\alpha+\delta)|^{2l}\ll 1.\qquad (3)
```

核对依据。两个不同频率之差的分母 $`q`$ 至多 $`z^4=L^{1/4}`$，其素因子可以分给四个原始分母，某一组的乘积至少 $`q^{1/4}`$。故 $`r_q\ge q^{1/20}`$。用 [Bourgain 2007，第 351 页说明 (2) 式 (1)](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3) 所述的任意模数子群估计，取门槛指数 $`1/21`$，在模 $`q`$ 的单位群内取 2 生成的子群，频率分子与 $`q`$ 互素。余周期代价至多 $`q/L`$。因此差频率上的余弦平均绝对值至多 $`C q^{-\gamma}`$，其中 $`\gamma>0`$ 固定。

令 $`Y`$ 为 $`l`$ 个独立等概率移位的和，取 $`l\gamma>3`$。各函数 $`e(\delta Y)`$ 的 Gram 矩阵绝对行和有界。对每个分母 $`q`$，该行只有至多 $`q`$ 个这样的差，各项绝对值至多 $`C^l q^{-l\gamma}`$。在此概率空间将 Bessel 上界用于 $`e(-\alpha Y)`$，即得 (3)。这里没有限制 $`\alpha`$ 的分母。

## 3. 平方筛只付一次常数

现在取 $`U=C_0 t^{-4l}`$，$`C_0`$ 足够大，$`\lambda`$ 足够小，保证上一节的范围。令 $`g`$ 是整数轴上的平方可和序列，Fourier 变换 $`\widehat g`$ 支撑于 $`\Omega_t`$。则

```math
 \sum_{x\in\mathbb Z}|g(x)|^2\rho(x)\le 2\|g\|_2^2 .\qquad (4)
```

展开左侧并用 Parseval。常数项正好是 $`\|g\|_2^2`$。非零项的绝对值之和至多为

```math
 \int_{\Omega_t}|\widehat g(\alpha)|^2
 \sum_{\delta\in\mathcal D}|\widehat\rho(\delta)|
 \mathbf1_{\Omega_t}(\alpha+\delta)\,d\alpha .
```

这里对两个 Fourier 因子的乘积取平方平均，并用 $`\delta`$ 与 $`-\delta`$ 的对称性。由 (3)，内和至多 $`C U^{-1/2} t^{-2l}\le1`$。这就证明 (4)。

因 $`\rho=G`$ 在高素数上成立，(4) 直接给出

```math
 G\sum_{x\in P}|g(x)|^2\le 2\|g\|_2^2.
```

若另有 $`\widehat g`$ 支撑于主弧，对 $`gV/\sqrt G`$ 用 [110 式 (2)](110-arc-transport.md) 的单素数版，所有筛多项式分母满足该式限制，得到

```math
 G\sum_{x\in P}|g(x)|^2\ll
 \frac hH\sum_{x\in\mathbb Z}|g(x)|^2\rho(x)
 \ll \frac hH\|g\|_2^2 .
```

由 $`\log U\ll\log(2/t)`$，两式对偶即为 (2)。对 $`0<t\le1`$ 积分，左侧变成全圆或主弧上的 $`\int |K_n|\,|S_f|^2`$。$`\int_0^1\log(2/t)\,dt`$ 有限，用这些非负积分支配两个实对称二次型，即得 (1) 的前两项。

## 4. 正负谱的抵消

写 $`[T]=\langle u,Tu\rangle`$。为得到 (1) 的末项，令 $`v=G_su`$。由 [111 式 (1)](111-arc-degree.md)，$`\|v\|_2\ll1`$ 且 $`\sum_x |v_x|^4\ll H/n`$。设 $`x\sim y`$ 表示一条移位边。逐行 Cauchy 给

```math
 \|Dv\|_2^2\ll\sum_y|v_y|^2\sum_{x\sim y}d(x),\qquad
 \sum_y\left(\sum_{x\sim y}d(x)\right)^2
 \le\sum_y\sum_{x\sim y}d(y)d(x)^2
 \le\sum_x d(x)^4 .
```

最后用 $`3ab^2\le a^3+2b^3`$ 及邻接对称性。由 111 的度数四次矩及 Cauchy，$`\|Dv\|_2\ll1`$，再用 $`K_s`$ 的算子界即可。

由 [112 式 (2)](112-isolated.md) 取平移参数零，有 $`[G_s^2]\gg1`$，上文给出 $`[G_s^4]\ll1`$。用

```math
 x^2\le B|x|+x^4/B^2
```

并取充分大的固定 $`B`$，可得绝对常数 $`c>0`$ 使

```math
 [|G_s|]\ge 2c,\qquad
 |[G_s]|\le c\ \Longrightarrow\quad
 [(G_s)_+]\ge c/2,\quad [(G_s)_-]\ge c/2 .
```

因此，若移位误差的一阶矩趋零，正负贡献各自都不会趋零。原题中还要加回 $`R_w(n)/n-[K_c]`$，这里没有控制该项，也没有判定 $`[G_s]`$ 的符号。

## 5. 核验范围

[ArcNorm.lean](../lean/ArcNorm.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.ArcNorm.overlap 核验非零平移的加权预算，BOC.ArcNorm.squareSieve 核验筛权不等式合并，BOC.ArcNorm.fourth 和 BOC.ArcNorm.split 核验四阶矩截断及正负分配。其余为纸面证明，尤其第 2 节使用的子群定理是外部输入。

下一步检验多重素数条件下，同一个大值集限制能否控制 $`D^j K_s`$ 的算子范数。
