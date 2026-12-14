# 131 · 给定缺失量时主弧差额的全部极限值

2026-12-14 · [题面](../README.md) · [缺失量](130-peak-loss.md) · [Lean](../lean/LimitRange.lean)

设 $`H=\log n,\ h=\log H`$。沿用 130 的记号，$`M`$ 是不超过 $`H`$ 而不整除 $`n`$ 的素数，$`E`$ 是超过 $`H`$ 而整除 $`n`$ 的素数。定义

```math
 \begin{gathered}
 r=h\sum_{p\in M}\frac1p,\qquad s=h\sum_{p\in E}\frac1p,\qquad
 \beta=\frac1H\log\frac n{\prod_{p\mid n}p},\\[3pt]
 \Delta=U_{B_H}(Q)-2C_2-([K_c]-[K_s]),\qquad \alpha=3-2\log 2.
 \end{gathered}
```

令 $`n`$ 沿偶数趋于无穷。固定 $`r\to R\ge0`$，其中 $`R`$ 有限，$`\Delta`$ 的所有可能极限恰好构成区间

```math
 \left[R-\log(2-e^{-R}),\ \alpha R\right].\qquad (1)
```

左端点可写成 $`-\log(1-(1-e^{-R})^2)`$，故当 $`R\downarrow0`$ 时等价于 $`R^2`$。这是先取极限再看所得函数在原点的行为。

**更细的结论。** 同时固定 $`\beta\to B,\ s\to S`$。可行条件恰为

```math
 0\le B\le1-e^{-R},\qquad 0\le S\le\log(2-B-e^{-R}).
```

此时令 $`\tau=-\log(2-B-e^S)`$，则 $`0\le\tau\le R`$，差额的全部极限为

```math
 \left[R-S,\ \alpha R-(\alpha-1)\tau-S\right].\qquad (2)
```

这里 $`\beta`$ 记录了重复素因子消耗的对数比例。下面分别证明限制和实现。

## 1. 用两个截点比较倒数和与对数和

取子列，使下列有界量均收敛。

```math
 d=\sum_{p\in M}\frac{\log p}H\to D,\qquad
 e=\sum_{p\in E}\frac{\log p}H\to J,\qquad
 h\sum_{\substack{p\in M\\p\ge H/h}}\frac1p\to u.
```

由素数定理 $`J=D-B`$。小于 $`H/h`$ 的素数对 $`d`$ 的贡献至多 $`O(1/h)`$。我们要证明

```math
 D\le1-e^{-u},\qquad S\le\log(1+J).\qquad (3)
```

取 $`a=e^{-u}`$。对 $`p\le aH`$，有 $`(\log p)/H-ah/p\le0`$。因此

```math
 D\le au+\limsup_{n\to\infty}
 \sum_{aH< p\le H}\left(\frac{\log p}{H}-\frac{ah}{p}\right)_+.
```

在这个固定比例区间内，$`\log p=h+O_a(1)`$，故取正部最多改变总和 $`O_a(1/h)`$。由 [129](129-arc-peak.md) 的分部求和，右端为 $`au+1-a-a\log(1/a)=1-a`$。对 $`b=1+J`$，当 $`p>bH`$ 时 $`h/p-(\log p)/(bH)\le0`$。同理，

```math
 S\le J/b+\limsup_{n\to\infty}
 \sum_{H< p\le bH}\left(\frac hp-\frac{\log p}{bH}\right)_+
 =J/b+\log b-(b-1)/b=\log b .
```

这也包括区间为空的情况。由 (3) 和 $`0\le u\le R`$，得到所列可行条件及 $`u\ge\tau`$。

由 130 式 (2)，在 $`H/h\le p\le H`$ 上位置权 $`F(\log p/h)`$ 一致趋于 1，而其余缺失素数的权介于 1 和 $`\alpha`$。故差额的极限至少是 $`R-S`$，至多是 $`u+\alpha(R-u)-S`$。这就给出 (2) 的两个限制。

## 2. 达到区间内任意一点

固定一组可行参数，取 $`\tau\le u\le R`$，设

```math
 a=e^{-u},\qquad t=1-a-B\ge e^S-1.
```

让实数 $`y`$ 趋于无穷，先取所有 $`p\le ay`$ 的乘积，再乘 $`2^{\lfloor By/\log 2\rfloor}`$。按下面的规则补入素数。

- 若 $`S>0`$，置 $`z=t/(e^S-1)\ge1`$。乘入全部 $`zy< p\le(z+t)y`$ 的素数。这段的对数和为 $`ty+o(y)`$，倒数和乘以 $`\log y`$ 趋于 $`\log((z+t)/z)=S`$。
- 若 $`S=0,\ t>0`$，乘入一个位于 $`[e^{ty},2e^{ty}]`$ 的素数。它提供相同的对数主项，倒数和的贡献趋于零。
- 若 $`S=t=0`$，无需补入任何素数。

最后，若 $`u< R`$，从最初的乘积中删去一个 $`p_0\sim(\log y)/(R-u)`$ 的素数。素数定理保证可取这样的 $`p_0`$，且它最终为奇素数。

所得 $`n`$ 满足 $`H=(a+B+t)y+o(y)\sim y`$，$`\beta\to B`$。把分界点从 $`y`$ 移到 $`H`$ 仅在相对宽度趋于零的区间内改变分类。该段的倒数和乘 $`h`$ 趋于零，由素数定理即得。故 $`s\to S`$，缺失区间 $`(ay,y]`$ 对 $`r`$ 的贡献趋于 $`u`$，单个 $`p_0`$ 补足 $`R-u`$。二者在 130 式 (2) 中的位置权分别趋于 1 和 $`\alpha`$。于是

```math
 \Delta\longrightarrow u+\alpha(R-u)-S.
```

让 $`u`$ 走遍 $`[\tau,R]`$ 即得 (2)。退化情形 $`R=0`$ 也由这一构造覆盖。

只固定 $`R`$ 时，(2) 直接给出 (1) 的限制，因为可以先取 $`\beta,s`$ 收敛的子列。为证明无空隙，取 $`B=0`$，令 $`S`$ 从 0 走到 $`\log(2-e^{-R})`$，每次取 $`u=R`$ 可覆盖从左端点到 $`R`$ 的部分。取 $`B=S=0`$ 再让 $`u`$ 从 $`R`$ 降至 0 即覆盖其余部分。

## 3. 对真实配对意味着什么

沿上述任一序列若 $`\Delta\to\delta`$，则由 [129](129-arc-peak.md) 和 [001](001-multiples-of-six.md)，**假如原题成立**，必有

```math
 \liminf\left(\frac{R_w(n)-AR_w}{n}-\alpha h\right)
 \ge (1-\log 2)(q_0+C_T)-2C_2-\delta-\frac1{1152}.
```

其中 $`q_0,C_T`$ 见 129。即使取 (1) 左端点对应的显式整数，这一真实配对下界也仍然待证。

[LimitRange.lean](../lean/LimitRange.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.LimitRange.cut 给出有限和的截点比较，threshold、bounds 核验反解及区间界，fill、segment 核验线性插值与新增区间的参数。极限和素数构造均为纸面推导。
