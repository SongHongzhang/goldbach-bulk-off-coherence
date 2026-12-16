# 282 · 消去所有奇素数处，仍有多少高度余量

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisUnit.lean)

沿用 [280](280-axis-frob.md)、[281](281-axis-quot.md)。用 $`-1`$ 代替三个评价点共同的因子 3。这样既保留逐行二进赋值，又可使每个其他有限处只见单位。以下分别检查同时比较及固定复嵌入能给什么。

## 1. 每一项都是单位或 2 乘单位

若 $`u`$ 为奇数阶单位根，取 $`s>0`$ 使 $`u^{2^s}=u`$。则

```math
 \prod_{j=0}^{s-1}(1+u^{2^j})=
 \begin{cases}1&u\ne1,\\[2pt]2^s&u=1.\end{cases} \qquad (1)
```

因为乘上 $`1-u`$ 就得到 $`1-u^{2^s}`$。当 $`u\ne1`$ 时各因子均为代数整数，故每个都是单位。于是对于 $`Q`$ 次单位根 $`v,w`$，差 $`-v-w`$ 正好在 $`v=w`$ 时为 2 乘单位，其余时候为单位。

令 $`T_-`$ 为 281 的商环乘法矩阵改用 $`-1,-\theta^D,-\theta^{-D}`$ 所得的矩阵，仍然只除一份中心。置 $`B=2^L T_-`$。则在所有二进处它都有相同的对角赋值表

```math
 d_p=L+k_p-Lc_p\ge0.
```

在其他有限处，不能预设评价矩阵仍然整可逆。改在标准幂基计算，三个乘法矩阵的项都是代数整数，因为模首一多项式 $`f`$ 取余无需除法。各自行列式是评价值的乘积，按 (1) 是 2 的幂乘单位，故在所有奇有限处都整可逆。因此 $`B`$ 的项全是代数整数，而且

```math
 \det B=2^{\sum_p d_p}\varepsilon,\qquad
 \varepsilon\ \text{为代数单位}.
```

## 2. 即使总损失只在一处，比较仍有固定余量

令 $`\lambda=a/(L\log 2)`$ 如 281，$`a>0`$ 满足 $`e^a=1+2a`$。以距离 1 放置两腿。[同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L239) 的总损失化为

```math
 \mathcal L=\log m-\log\sum_{p\in P}2^{-\lambda d_p}
 \le\lambda h_\infty(B).
```

所有二进处给同一值，无需选择地点。由算术平均不小于几何平均，

```math
 \mathcal L\le\lambda(\log 2)\,\overline d,\qquad
 \overline d=m^{-1}\sum_{p\in P}d_p.
```

另一方面，在每个复嵌入下，Frobenius 范数至少是 $`\sqrt m`$ 乘行列式绝对值的 $`m`$ 次方根。对嵌入平均对数，单位的贡献为零，得到

```math
 \boxed{\lambda h_\infty(B)-\mathcal L
 \ge \tfrac12\lambda\log m=a+o(1).} \qquad (2)
```

最后一步用 $`2L\log 2\sim H`$ 和素数定理。把 $`B`$ 换回 $`T_-`$ 时，局部值指数乘回 $`e^a`$，(2) 这段对数余量不变。281 式 (1) 给 $`V(T_-)/m=1+O(h/H)`$，而要按 281 式 (2) 分辨固定的归一化正余量，需要在 $`1/H`$ 尺度控制该比值。直接从总高度代入下界会损失一个固定比例。这个限制适用于这张矩阵和上述放置，不涉及其他张量或利用嵌入间抵消的办法。

## 3. 不取总高度，保留一次完整平方周期

取 $`s`$ 为使 $`Q=2^s-1>2n`$ 的最小正整数，固定复数 $`\theta=e^{2\pi i/Q}`$。用 280 的 $`A`$ 定义

```math
 C=\frac{A(-1)^2}{A(-\theta^D)A(-\theta^{-D})},
 \qquad b=Nr_n-\sum_{w\ne n}r_w .
```

这里 $`\sigma`$ 仍为 $`\theta\mapsto\theta^2`$。实际有

```math
 \boxed{\prod_{j=0}^{s-1}\sigma^j C=2^{sb}.} \qquad (3)
```

从每项 $`-v-w`$ 提出 $`-v`$。分子分母的负号和单位根因子两两抵消，剩余用 (1)。中心读两份，各有 $`Lr_n`$ 个 2，移位各读一份。这一等式还可在商环逐行使用。

更具体地，令

```math
 G_w(t)=\sum_{p,q\in P}\log|1+e^{2\pi i t(p+q-w)}|.
```

沿整个平方周期平移下标不改和，故 (3) 给出

```math
 \frac b{U_0}=\frac{H^2}{ns\log 2}\sum_{j=0}^{s-1}
 \left(G_n(2^j/Q)-\frac1N\sum_{w\ne n}G_w(2^j/Q)\right). \qquad (4)
```

只出现 $`s`$ 个相位，无一因子为零。下一步检验能否利用移位平均估计这条周期和，特别是接近半整数处的对数奇点。直接以 (1) 逐项消去周期会回到原来的配对数。

[AxisUnit.lean](../lean/AxisUnit.lean) 严格核验 8 条声明，限标准三公理子集。包含 (1) 的一般域恒等式、非负赋值与高度余量传递。商环整性、同时比较应用、(3) 和 (4) 的整体合并为纸面证明。原题未证。
