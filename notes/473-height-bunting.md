# 473 · 小素数先平均，中位数的误差小于均方预算

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightBunting.lean)

沿用 [472](472-height-quetzal.md) 的升阶相位和同一幂次。令 $`H=\log n,h=1+\log H`$，取 $`5\le B\le H`$。在每张表中，先对不超过 $`B`$ 的素数坐标取全平均，其余坐标固定，所得和记为 $`C_v^{(B)}`$。这恰好删掉任一端含有这些素因子的行。剩余的幂次在

```math
 \Gamma=\prod_{B< p\le\sqrt n,\ p\ {\rm prime}}\mathbb Z/p
```

上均匀分布，所有表共用这一点。定义

```math
 T=\frac{H^2}{n}\Re\Delta C^{(B)},\qquad
 a=\frac{H^2}{n}\Delta R,\qquad
 W(v)=\prod_{p\mid v,\ p\ge3,\ p\ {\rm prime}}\frac{p-1}{p-2}.
```

证明对每个充分大的偶数，任一中位数满足

```math
 \boxed{|\mathrm{med}(T)-a|\ll W(n)/B\ll h/B.} \qquad (1)
```

以下估计不假设中心或某个移位已有素数配对。

## 1. 只在禁类重合时付费

对 $`d=\gcd(Q,xy)`$ 的行数 $`M_d(v)`$，在 [472 第 3 节](472-height-quetzal.md) 的小分母筛中保留整除 $`v`$ 而不整除 $`d`$ 的素数，只禁一类。筛权局部因子由 $`2/(p-2)`$ 换成 $`1/(p-1)`$，对数期望只会降低。对 $`d\le H^8`$，

```math
 \frac{H^2}n M_d(v)
 \ll W(v) B_d,\qquad
 B_d=\frac{2^{\omega(d)}}d\prod_{p\mid d,\ p\ {\rm prime}}(1-2/p)^{-1}.
```

这是因为去掉一个禁类的损失恰为 $`(1-1/p)/(1-2/p)`$。由 Mertens 乘积以及大于 $`H`$ 的素因子倒数和有界，$`W(n)\ll h`$。又 $`W(v)\le(v/\varphi(v))^3`$，故 [106 式 (4)](106-critical-band.md) 给出移位平均 $`A W\ll1`$。

将 $`T-a`$ 按素因子支撑 $`d>1`$ 分组写为 $`\sum_d Z_d`$。每组是只用该支撑的实函数，针对任意一个支撑内的坐标取平均就为零，因为标记只能是一或二。因此各组两两正交，并且

```math
 \|Z_d\|_\infty\ll W(n) B_d\qquad (d\le H^8).
```

对大分母，472 的上界给 $`M_d\ll n/H^6+\sqrt n`$。取出一次最大值，再用总行数以及移位平均的平方凸性，可得

```math
 \sum_{d>H^8}\omega(d)\mathbb E Z_d^2\ll H^{-1}.
```

这里用 $`\omega(d)\ll H`$。为在 $`B`$ 接近 $`H`$ 时也适用，改对大分母用 $`2^{\omega(d)}\ll d^{1/8}`$，得 $`M_d\ll n/H^7+n^{1/4}`$，故末界可取 $`O(H^{-2})`$。

## 2. 删除一个坐标的代价

设 $`s=W(n)/B`$。分开单素数与其余各组，

```math
 T-a=L+U,\qquad L=\sum_p Z_p,\qquad
 U=\sum_{\omega(d)\ge2} Z_d.
```

各 $`Z_p`$ 独立，$`\|Z_p\|_\infty\ll s`$，大于 $`H^8`$ 的情形用上节的大分母界。写 $`U_p`$ 为从 $`U`$ 中去掉所有支撑含 $`p`$ 的组后所得的和。则

```math
 \mathbb E U^2\le
 \sum_p\mathbb E(U-U_p)^2
 =\sum_{\omega(d)\ge2}\omega(d)\mathbb E Z_d^2
 \ll s^2. \qquad (2)
```

确实，对小分母可用 $`\omega(d)\le\omega(d)(\omega(d)-1)`$，选两个有序素因子，得到上界

```math
 C W(n)^2
 \left(\sum_{p>B} B_p^2\right)^2\prod_{p>B}(1+B_p^2)
 \ll W(n)^2/B^2.
```

若直接估计全部组的二阶矩，上述方法只给 $`O(W(n)^2/B)`$。中位数可以另行利用单素数项的独立性。

## 3. 方差大小未知时的中位数

令 $`\sigma^2=\mathbb E L^2`$。只在 $`\sigma>0`$ 时，将 $`T-a`$ 除以 $`\sigma`$，用 [Chen–Shao，定理 2.1 式 (2.5)](https://arxiv.org/pdf/0708.4272#page=3)。第 $`p`$ 个输入是独立的模 $`p`$ 坐标，它与 $`(U_p,L-Z_p)`$ 联合独立。线性项已归一，定理中截断的二、三阶代价由三阶绝对矩控制。因此到标准正态分布函数的最大距离至多

```math
 C\frac{\sum_p\mathbb E|Z_p|^3}{\sigma^3}
 +\frac{\mathbb E|LU|+\sum_p\mathbb E|Z_p(U-U_p)|}{\sigma^2}
 \ll s/\sigma.
```

首项提出一次最大值，后两项由 Cauchy 和 (2) 得到。记右端为 $`\delta/\sigma`$，$`\delta=C_0s`$，取常数也使 $`\|U\|_2\le\delta`$。若 $`\sigma>10\delta`$，由正态分布函数在零附近的增量至少为 $`\min(|t|,1)/10`$，得到 $`|\mathrm{med}(T)-a|\le10\delta`$。这里对左右极限分别使用分布函数界，允许原子。若 $`\sigma\le10\delta`$，包括零在内，由中位数的定义和正交性，

```math
 \tfrac12|\mathrm{med}(T)-a|^2\le\sigma^2+\mathbb E U^2\le101\delta^2.
```

这证明了 (1)。

## 4. 一个多数条件

取 $`B=h\log(2h)`$。因为 $`|\Gamma|`$ 为奇数，若对每个充分大偶数有

```math
 \boxed{\#\{k\in\Gamma:T(k)\ge\Delta M_{\rm arc}/n-1/2304\}>
 |\Gamma|/2,} \qquad (3)
```

则由 (1) 和 [465 第 3 节](465-height-potoo.md) 的转移可得题面。这里剩余误差趋零，能用题面较宽的 $`1/1152`$ 吸收。仅靠上一节提到的直接均方预算，在这个 $`B`$ 下尚不能保证误差趋零。

(3) 仍待证。[472](472-height-quetzal.md) 的负频率结论针对未经小素数平均的表。下一步把 (3) 写成实对称整矩阵的惯性指数条件，检查能否用局部张量变换比较正、负子空间。

Lean 核验筛损失代数、选取两素因子、有限三阶代价、中位数的两种标量界和阈值转移。筛、支撑正交、概率定理应用和题面归约为纸面证明。
