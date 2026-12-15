# 202 · 由预筛矩阵的几何值恢复奇异级数

2026-12-16 · [题面](../README.md) · [斜率判据](201-cover-slope.md) · [Lean](../lean/SieveEnd.lean)

[201](201-cover-slope.md) 在一个尺度把合数压到自环以下。这里先删去有小素因子的行，保留其余各行的全部赋值。这样可以独立算出几何值，且在全尺度上一致地把二进局部值的指数近似成低次多项式。这个多项式的常数项仍待估计。

## 1. 两个端点

设 $`H=\log n,\ h=\log H,\ u=\lceil h\rceil,\ Y=n^{1/u},\ X=n/H^5`$。令 $`w`$ 遍历中心和题面的移位。对 $`x\in[2X,n-2X]\cap\mathbb Z`$，只保留 $`x,w-x`$ 都没有不超过 $`Y`$ 的素因子的行。两数均在 $`(X,n]`$ 中。用 [198 第 1 节](198-short-rank.md) 的未截断互素分解数，在对角线上填入两数的分解数之积，即 $`2^{k_x}`$，其中

```math
 k_x=\omega(x)+\omega(w-x)-2
```

而 $`\omega`$ 只数不同素因子。取两点间距 1。按[二进矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，在 $`z=2^{-\lambda}`$ 处，局部值的指数为

```math
 F_w(z)=\sum_{x\ {\rm retained}} z^{k_x}.
```

在 $`z=1`$ 处得到几何值的指数。常数项满足 $`F_w(0)=r_w+O(\sqrt n H)`$，其中 $`r_w`$ 沿用 [197](197-place-union.md)。因为只有两端都是素数幂才贡献常数项，高次素数幂至多 $`O(\sqrt n H)`$ 个，而真素数对不会被删。

取 $`V=\prod_{p\le Y}(1-1/p)`$，$`\beta=(H^2 V^2)^{-1}\sim e^{2\gamma}/u^2`$。下面两个纸面估计对所有这些 $`w`$ 一致。

```math
 \boxed{\displaystyle \beta\frac{H^2}{n}F_w(1)=\mathfrak S(w)+o(1).}
 \qquad (1)
```

取 $`d`$ 为不小于 $`400\log u`$ 的最小偶数，$`F_{w,d}`$ 为保留次数至多 $`d`$ 的部分。则

```math
 \boxed{\displaystyle \frac{H^2}{n}
 \sup_{0\le z\le1}|F_w(z)-F_{w,d}(z)|=o(1).}
 \qquad (2)
```

这里的尺度可以随 $`n`$ 改变。证明 (2) 时连 $`z=1`$ 都不使用权重衰减。

## 2. 分组计算几何值

设 $`\nu_p`$ 为 $`0,w`$ 模 $`p`$ 的不同余类数，$`D_w=\prod_{p\le Y}(1-\nu_p/p)`$。因 $`w`$ 为偶数，$`\nu_2=1`$。由 [004](004-truncation.md) 的欧拉乘积，逐因子有

```math
 D_w=V^2\mathfrak S(w)\left(1+O((u+1)/Y)\right).
```

对 $`p>Y`$，不整除 $`w`$ 的尾按 $`1/(p-1)^2`$ 求和，整除者至多 $`u+1`$ 个，各付 $`O(1/Y)`$。下面证明更一般的计数，允许先限制在任一模 $`q`$ 的剩余类，$`q`$ 的全部素因子须大于 $`Y`$，允许 $`q=1`$。写 $`L`$ 为原整数区间的长度。该类中保留行数为

```math
 \frac Lq D_w(1+O(u^{-100}))+O(n^{0.6}).\qquad (3)
```

把小素数分为 $`Y^{2^{-i-1}} < p \le Y^{2^{-i}}`$ 各组，从 $`i=0`$ 开始，至上端小于 2 为止，共 $`O(h)`$ 组。由 Mertens 估计，每组内 $`\sum\nu_p/p`$ 有绝对上界 $`C`$，故每组的乘积密度有一致正下界。令 $`m_i`$ 为第 $`i`$ 组命中的素数个数，$`I_i=\mathbf1_{m_i=0}`$。取

```math
 r_i=2\lfloor u/8\rfloor+2i,\qquad
 U_i=\sum_{j=0}^{r_i}(-1)^j\binom{m_i}{j},\qquad
 D_i=\binom{m_i}{r_i+1}.
```

偶、奇两阶容斥给 $`0\le I_i\le U_i`$，$`U_i-I_i\le D_i`$。逐项换因子得到

```math
 0\le\prod_i U_i-\prod_i I_i
       \le\sum_i D_i\prod_{j\ne i}U_j .
```

展开右边及上界乘积，各项涉及的不同素数之积至多为

```math
 Y^{\sum_{i\ge0}(r_i+1)2^{-i}}\le n^{1/2+O(1/u)} .
```

每个乘积中，每个平方自由模数 $`a`$ 至多出现一次。固定的剩余类与这些条件互素，中国剩余定理给每项主项 $`(L/q)\prod_{p\mid a}(\nu_p/p)`$ 和至多 $`O(2^{\omega(a)})`$ 的误差。用 $`2^{\omega(a)}\le\sum_{b\mid a}1`$，连同组数一起求和为 $`O(n^{0.6})`$。

计算主项时各素数按概率 $`\nu_p/p`$ 独立命中。每组的 $`D_i`$ 期望至多为 $`C^{r_i+1}/(r_i+1)!`$，这些上界的和小于任意固定负幂 $`u^{-A}`$。各组的 $`I_i`$ 期望有一致正下界，所以把 $`U_i`$ 期望换成 $`I_i`$ 期望只带来相对误差 $`O(u^{-100})`$，误差项的乘积和同样如此。这给出 (3)。取 $`q=1`$，用 $`L=n+O(X)`$ 和 $`\mathfrak S(w)\ll h`$，得 (1)。

## 3. 高赋值行数

若两个数有公共素因子，则此因子大于 $`Y`$ 且整除 $`w`$，故这样的行至多为 $`O((u+1)n/Y)`$。对其余行，$`k_x>d`$ 意味着有多于 $`d`$ 个互异的大素数。取最小的 $`r=\lfloor d/8\rfloor`$ 个，它们的乘积 $`q`$ 至多为

```math
 (x(w-x))^{r/d}\le n^{1/4}.
```

这是因为最小的 $`r`$ 个对数的平均不超过全体平均。每个 $`q`$ 对应至多 $`2^r`$ 个剩余类，指定其各素数落在左端或右端。应用 (3)，总误差至多 $`O(n^{0.85}2^r)`$。主项总和至多为常数倍的

```math
 nD_w\frac{(2\sum_{Y < p\le n}1/p)^r}{r!}
 \le nD_w\left(\frac{(2e+o(1))\log u}{r}\right)^r.
```

此处再次用 Mertens 估计。因 $`r\sim50\log u`$ 且 $`H^2D_w\ll u^2h`$，乘以 $`H^2/n`$ 后趋于零。每个被截行在整个区间的贡献介于 0 和 1，故 (2) 成立。

## 4. 接到有向差

令 $`A_n`$ 表示对移位平均，写

```math
 R(z)=\frac{H^2}{n}\big(F_n(z)-A_n F_w(z)\big),\qquad
 \Delta(n)=\mathfrak S(n)-M_n(n)/n .
```

这里 $`M_n(n)`$ 是 [183](183-local-smith.md) 的实际主弧中心。由 (1)、常数项公式、[197 式 (3)](197-place-union.md) 和 [004](004-truncation.md) 得

```math
 \frac{J(n)}n = \Delta(n)+R(0)-\beta R(1)+o(1),
 \qquad \Delta(n)\ge-o(1).\qquad (4)
```

几何端已经单独给出应扣去的奇异级数差。下一步要把 $`R(0)-\beta R(1)`$ 同时写成正尺度局部值的线性组合，并限制权重绝对值之和。直接从 (1) 不能推出常数项下界。

[SieveEnd.lean](../lean/SieveEnd.lean) 在 [009](009-marks.md) 的严格环境通过 7 条声明，限标准三公理。核验多组乘积的误差传递、三类局部因子、最小对数的求和界、尾部逐项控制和归一化。筛法及渐近合并是纸面推导。原命题未证。
