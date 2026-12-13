# 008 · 中心主弧能保留多少奇异级数

2026-12-14 · [题面](../README.md) · [主弧截尾](004-truncation.md) · [有限比较的 Lean 证明](../lean/DivisorLaw.lean)

**纸面结果。** 让 $`n`$ 沿正偶数趋于无穷。[004](004-truncation.md) 的中心主弧系数与完整主项之比，记为 $`M(n)/(n\mathfrak S(n))`$。它的全部子列极限恰为

```math
\left[\alpha,1\right],\qquad
\alpha=e^{-\gamma}(3-2\log 2)=0.90603033\ldots.
```

下端点由素数连乘积达到。更强的是，区间内每个值都能用同一类整数实现，只需在素数连乘积上额外乘一个 2 的幂。这些整数的移位平均主项同时趋于最小值。这给出了检验逐偶数算术估计的一族参数。

## 1. 用有限个素数描述截尾

记 $`H=\log n`$，$`Q=\lfloor\log_2(n+2)\rfloor^2`$。对有限素数集合 $`A`$ 定义

```math
w(d)=\frac{\mu^2(d)}{\varphi(d)},\quad
Z_A=\prod_{p\in A}(1-1/p)^{-1},\quad
F_A(x)=\frac{1}{Z_A}\sum_{\substack{d\le x\\ d\mid\prod_{p\in A}p}}w(d).
```

把每个素数 $`p\in A`$ 以概率 $`1/p`$ 独立选入乘积。恰好得到 $`d`$ 的概率是 $`w(d)/Z_A`$，所以 $`F_A`$ 是这个乘积的分布函数。设 $`A_n`$ 是 $`n`$ 的不同素因子集，则

```math
\frac{M(n)}{n\mathfrak S(n)}=F_{A_n}(Q)+o(1).
```

具体地，沿用 [004 第 2、3 节](004-truncation.md) 的 $`B_n^*,E,W`$。逐项误差的绝对值估计给出

```math
\left|\frac{M(n)}{n}-B_n^*\sum_{d\mid n,\ d\le Q}w(d)\right|
\ll E+o(1),\qquad E\log Q\ll 1+W.
```

这里 $`W=Z_{A_n}\ge1`$，且 $`\mathfrak S(n)=B_n^*W`$、$`B_n^*\ge C>0`$。除以奇异级数即得。这一步只得到相对误差趋零，原题中的绝对误差预算仍需单独验证。

## 2. 为什么只要看素数连乘积

加入一个新素数 $`p`$ 后，原分布函数变为

```math
(1-1/p)F_A(x)+F_A(x/p)/p.
```

它只会下降，降幅至多 $`1/p`$。将两个集合分别扩为它们的并，得到

```math
F_A(x)\ge F_B(x)-\sum_{p\in A\setminus B}\frac1p.
```

令 $`B_y`$ 为所有不超过 $`y`$ 的素数。取 $`A=A_n,\ B=B_H`$，则

```math
\sum_{p\mid n,\ p>H}\frac1p
\le\frac{\sum_{p\mid n}\log p}{H\log H}
\le\frac1{\log H}.
```

故下界只需计算 $`F_{B_y}(x)`$ 在 $`x\asymp y^2`$ 的极限。反过来，取 $`n_y=\prod_{p\le y}p`$，切比雪夫估计给出 $`\log n_y\asymp y`$，此时就有 $`A_{n_y}=B_y`$ 和 $`Q\asymp y^2`$。

## 3. 计算常数

先去掉素因子限制。对 $`x\ge1`$ 有

```math
U(x)=\sum_{d\le x}w(d)=\log x+O(1).
```

证明如下。令 $`h(k)=1/k`$，作狄利克雷卷积 $`w=h*g`$。乘法函数 $`g`$ 在素数幂上的值为

```math
g(p)=\frac1{p(p-1)},\qquad
g(p^2)=-g(p),\qquad g(p^j)=0\quad(j\ge3).
```

局部因子相消，故 $`\sum g(k)=1`$。由欧拉乘积，$`\sum |g(k)|(1+\log k)`$ 有限，因为带对数的一项可由常数倍的 $`\sum_p(\log p)/p^2`$ 控制。将调和和代入卷积后，截去 $`k>x`$ 的误差乘以 $`\log x`$ 也有界，得到所需估计。

因此把 $`x\asymp y^2`$ 换成 $`y^2`$，分子只改变 $`O(1)`$。在 $`d\le y^2`$ 内至多出现一个大于 $`y`$ 的素因子。剔除它得到

```math
Z_{B_y} F_{B_y}(y^2)
= U(y^2)-\sum_{p>y,\ p\le y^2}\frac{U(y^2/p)}{p-1}.
```

由于 $`y^2/p< p`$，余因子自动与 $`p`$ 互素。用 [Mertens 估计，定理 6.3.1](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，右侧的被减项等于

```math
2\log y\sum_{p>y,\ p\le y^2}\frac1p
-\sum_{p>y,\ p\le y^2}\frac{\log p}{p}
+O(1)
=(2\log 2-1)\log y+O(1).
```

将 $`1/(p-1)`$ 改为 $`1/p`$ 的误差为 $`O((\log y)/y)`$。所以分子等于 $`(3-2\log 2)\log y+O(1)`$。[Mertens 乘积公式 2.13.1](https://dms.umontreal.ca/~andrew/Courses/Chapter2.pdf#page=16) 给出 $`Z_{B_y}=e^\gamma\log y+O(1)`$。相除得到 $`\alpha`$。

## 4. 中间值全部出现

固定 $`y`$，考察 $`n=2^k n_y`$，其中 $`k`$ 从 0 开始增加。素因子集始终为 $`B_y`$。令相应的主弧参数为 $`Q_k`$，则 $`Q_k`$ 单调趋于无穷，且 $`Q_{k+1}\le4Q_k`$。这是因为 $`2n+2\le2(n+2)`$。每次增长至多带来

```math
F_{B_y}(Q_{k+1})-F_{B_y}(Q_k)
\le\frac{U(4Q_k)-U(Q_k)}{Z_{B_y}}
\ll\frac1{\log y}.
```

初值趋向 $`\alpha`$，终值达到 1。对任意固定 $`\alpha< r\le1`$，取第一次达到或超过 $`r`$ 的下标。超出的部分趋于零。结合第 1 节和 $`F_A\le1`$，子列极限集合就完全确定了。

## 5. 移位主弧与真正的算术要求

沿用 [001](001-multiples-of-six.md) 的非负奇除数展开和 [004](004-truncation.md) 的周期频率 $`\rho_d(n)`$。只留 $`d=1,3,5,15`$，无需估计其余项的大小即可得到

```math
\frac{AM}{n}\ge
2C\left(1+\frac{\mathbf 1_{3\nmid n}}2\right)
\left(1+\frac{\mathbf 1_{5\nmid n}}{12}\right)-o(1).
```

模 3、5 和 15 时，$`\pm 2^j`$ 都遍历整个单位群。模 15 时 2 的幂只有 4 个值，加入负号后才有 8 个。因此当 $`(n,15)=1`$ 时，除数 15 贡献的括号内交叉项正好是 $`1/24`$。

在第 4 节的全部序列上，任意固定奇除数 $`d>1`$ 最终都与 $`n`$ 不互素，于是 $`\rho_d(n)=0`$。由 [004 第 1 节](004-truncation.md) 的一致收敛，$`AM/n\to2C`$。这也是所有偶数上的最小子列极限。

**若原命题成立**，由 [007](007-clip.md) 和 $`AR\ge0`$ 得

```math
\frac{R(n)}{n}\ge\frac{M(n)}n-\frac{AM}n-\frac1{1152}-o(1).
```

沿任意满足 $`\mathfrak S(n)\to\infty`$ 的偶数序列，$`AM/n`$ 一致有界，故必有

```math
\liminf\frac{(\log n)^2 N(n)}{n\mathfrak S(n)}\ge\alpha.
```

在第 4 节选出的序列上，右端可换成相应的 $`r`$，因为 $`\mathfrak S(n)\sim e^\gamma\log y`$。特别地，即使只看素因子集合相同的整数，若错误地把中心主弧一律补全，也可能把这条必要下界的系数从约 0.906 提到 1。这里算出的锐常数针对主弧比例。真素数对数目是否达到上述下界仍然未知。

## 核验范围

[DivisorLaw.lean](../lean/DivisorLaw.lean) 的 `BOC.Law.cdf_bounds`、`insert_bounds`、`union_bounds`、`compare_sets` 和 `prime_budget` 证明有限子集权重的归一化范围、第 2 节的集合比较及大素数损失界。最后一条明确假设遗漏素数不小于 $`H>1`$ 且其对数和不超过 $`H`$。以 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 验证，只有标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false DivisorLaw.lean
```

从主弧到有限分布、极限计算、移位和算术推论均为纸面论证。下一步保留与分母有关的截尾，检验是否能在真素数序列中直接扣除与之匹配的周期项，并把误差控制到 $`o(n)`$。
