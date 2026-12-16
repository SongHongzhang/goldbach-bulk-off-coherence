# 558 · 删去四分之一坐标，灵敏度仍有同阶下界

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightSungrebe.lean)

沿用 [556](556-height-longspur.md) 的记号。对角阵 $`D`$ 取相邻正整数 $`a,b=a+1`$，$`U,V`$ 为整可逆矩阵。令

```math
 A=UDV,\quad t=\sqrt{ab},\qquad
 B_j=Ue_j e_j^{\mathsf T} V,\quad w_j=\|B_j\|_{\mathrm F}.
```

对每个奇异值 $`s`$ 记 $`z_s=|s-t|`$ 和 $`e_s=s^2-t^2-2t^2\log(s/t)`$。由 556，切线损失 $`E=\sum e_s`$ 满足 $`e_s\ge z_s^2`$。以下只用一张表。

**纸面定理。** 对任意这样的换基，

```math
 \#\{j:w_j< a/5\}\le 50E .
```

从而若 $`E\le N/100`$，对任意 $`|K|\le N/4`$，

```math
 \boxed{\sum_{j\notin K}w_j^2\ge a^2N/100.}
```

确实，至少还有 $`N/4`$ 项各自达到阈值。无需对删去项的大小作任何限制。

## 1. 把相同标记的列放在一起

设 $`a\ge5`$。固定 $`d=a`$ 或 $`b`$，选取 $`m>0`$ 个标记等于 $`d`$ 的位置。令 $`X`$ 为 $`U`$ 的这些列，$`Y`$ 为 $`V^{-1}`$ 的相同列。由 $`AY=dX`$ 得到整数对称矩阵

```math
 \Delta=X^{\mathsf T}X-Y^{\mathsf T}Y=X^{\mathsf T} T_d X,\qquad
 T_d=I-d^2(AA^{\mathsf T})^{-1}.
```

这里先作差再估体积。因 $`a+2/5\le t\le a+3/5`$，在 $`(a,b)`$ 外的奇异值至多 $`25E/4`$ 个。在其余的左奇异子空间上，$`T_d`$ 对 $`d=a`$ 正定，对 $`d=b`$ 负定。将 $`X`$ 的列空间与该子空间相交，拉回得 $`\Delta`$ 至少有 $`m-25E/4`$ 个相应符号的特征值。

## 2. 控制逆矩阵的极端方向

写 $`p_r(C)`$ 为最大的 $`r`$ 个奇异值之积，即第 $`r`$ 外幂的算子范数。对任意 $`r\ge1`$，若 $`E/r\le4/25`$，则

```math
 p_r(T_d)^{1/r}< \frac{5}{2a}. \qquad (1)
```

事实上 $`a(s+d)\le 2\max(s,t)^2`$，在 $`s\le t`$ 时用 $`d,t\le b`$，在 $`s\ge t`$ 时右侧增长更快。又

```math
 \log(t^2/s^2)= e_s/t^2+1-s^2/t^2\le e_s/t^2+2z_s/t .
```

因此即使 $`s`$ 极小也有

```math
 a|1-d^2/s^2|\le 2(z_s+3/5)\exp(e_s/t^2+2z_s/t).
```

在给出最大乘积的 $`r`$ 项中，$`z_s`$ 的平均至多 $`\sqrt{E/r}\le2/5`$。对前一因子用算术几何平均，后一因子直接合并，得上界 $`2\exp(4/625+4/25)<5/2`$，最后用 $`\exp(-x)\ge1-x`$。这证明 (1)。

## 3. 非零整数子式的代价

取 $`m\ge25E/2`$。第 1 节给出 $`r=\mathrm{rank}\,\Delta\ge m/2`$，故可用 (1)。取一个非零的 $`r`$ 阶子式，按外幂的次乘性，

```math
 1\le p_r(\Delta)\le p_r(X)^2 p_r(T_d)
 \le\left(\frac{\|X\|_{\mathrm F}^2}{r}\right)^r p_r(T_d).
```

若所选列的长度平方都小于 $`a/5`$，则括号小于 $`2a/5`$，矛盾。这里借用了 [12 月 11 日稿的秩与子式比较](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L519) 的做法。整数下界来自两套列的 Gram 矩阵之差，无需假设有共享指标的恒等块。

两种标记合计短列至多 $`25E`$ 个。对 $`A^{\mathsf T}=V^{\mathsf T}DU^{\mathsf T}`$ 重作一次，短行也至多 $`25E`$ 个。其余位置两长度相乘至少 $`a/5`$。若 $`a<5`$，每项都是非零整矩阵，结论直接成立。

**勘误与边界。** [556 第 3 节](556-height-longspur.md) 末的类大小由 [535 第 2 节](535-height-shama.md) 应为 $`m_r\sim4X/(\varphi(W) B_0)`$，原式漏了因子 $`W/\varphi(W)`$。每类入选比例仍为 $`O(h/H)`$，不影响 556 和 [557](557-height-shelduck.md) 的结论。本篇控制单项灵敏度。许多翻转相加时可能抵消，下一步要将两端的整数 Gram 差一起使用，估计整系数和的大小。

Lean 复核秩损失、奇异值两侧的标量界、对数尾项的代数、指数常数及删点后的费用。矩阵分解、外幂与计数证明在纸面上完成。
