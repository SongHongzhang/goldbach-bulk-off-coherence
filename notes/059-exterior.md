# 059 · 把逐点未知项缩到一个弧外系数

2026-12-14 · [题面](../README.md) · [前一篇](058-density-fourier.md) · [Lean](../lean/Exterior.lean)

在区间 $`[n,2n]`$ 内，题面中余弦平均的长度至多有两个取值。对这两个权分别作一次 Bessel 估计，可以同时控制中心减移位的组合，不必逐个标记坏移位。本篇也把 [045](045-bias-criterion.md) 的稀少移位估计细化到按乘法阶求和。

## 1. 对每一个和数的分拆

取 [058](058-density-fourier.md) 的 $`A\ge2`$、$`H=\log n`$、$`h=\log H`$、$`k=\log h`$ 和

```math
 Y=\exp(\eta H/k),\qquad X=2(A+5)k.
```

若有本原导子 $`d\le Y`$ 的实零点 $`\beta`$ 落在 $`0<\lambda=(1-\beta)H\le X`$，取 $`Q=Y^2`$，保留 058 的 $`\theta_d`$。否则取 $`Q=Y`$，下文含 $`\theta_d`$ 的项置零。令 $`\mathcal M`$ 是分母不超过 $`Q`$、半径 $`Q/n`$ 的辅助弧并，$`S`$ 用所有 $`p\le3n`$ 的素数对数权。

对每个偶数 $`n\le m\le2n`$，以 $`K_m`$ 表示题面余弦平均，$`M_m(v)`$ 表示用题面素数范围和主弧算出的频率 $`v`$ 的实部。定义

```math
 \begin{aligned}
 E_n(m)&=\frac1m\Re\int_{\mathcal M^c}
 (1-K_m(\alpha))S(\alpha)^2 e(-m\alpha)\,d\alpha,\\[3pt]
 P_n(m)&=\mathfrak S(m)(1+\theta_d(m)e^{-2\lambda})-M_m(m)/m.
 \end{aligned}
```

这里 $`\mathfrak S`$ 是完整奇异级数，$`J(m)`$ 是冻结积分的实部。无条件的纸面结论为

```math
 \frac{J(m)}m=P_n(m)+E_n(m)+O(k/h),\qquad
 \sum_{\substack{n\le m\le2n\\2\mid m}} |E_n(m)|^2
 \ll nH^6/Q .
 \qquad (1)
```

因此 $`|E_n(m)|>1/H`$ 的偶数至多 $`O(nH^8/Q)`$ 个。这一界小于 $`n`$ 乘任意固定的对数负次幂，但没有给出固定的幂次节省。参数 $`n`$ 在同一段内保持不变。特别地，(1) 的第一式可单独取 $`m=n`$，第二式不能沿对角线直接使用。

## 2. 移位时保留同一组弧

记 $`\mathcal D_m f=f(m)-(2L_m)^{-1}\sum_{i=1}^{L_m}(f(m+2^i)+f(m-2^i))`$。对所有这些频率 $`v`$，用同一个 $`S`$ 取全圆系数，算到全部有序素数对。与使用 $`S_m`$ 的系数相比，改变的每一对至少有一个素数不超过 $`\sqrt m`$，因为 $`|v-m|\le\sqrt m`$。每个频率的总差至多 $`O(\sqrt n H^2)`$。

由 [006](006-circle.md) 和 [007](007-clip.md)，去除小截断只需 $`O(1/H)`$ 的归一化误差。把全圆分成 058 的辅助弧及其补集，再减去原题主弧。由 058 式 (1) 得

```math
 \begin{aligned}
 \frac{J(m)}m&=E_n(m)+\mathcal D_m f+O_A(h^{-A}),\\[3pt]
 f(v)&=\frac vm\mathfrak S(v)(1+K_*(v))-M_m(v)/m .
 \end{aligned}
 \qquad (2)
```

$`K_*(v)`$ 为 058 的零点修正比例，与余弦平均 $`K_m`$ 分开记号。由于 $`\log v=H+O(1)`$，Beta 函数在 $`(1,1)`$ 附近光滑，故

```math
 K_*(v)=\theta_d(v)e^{-2\lambda}+O_A(k/H).
```

乘上 $`\mathfrak S(v)\ll h`$ 及把 $`v/m`$ 改成 1 的误差均为 $`O_A(h^{-A})`$。于是 (2) 的中心项可用 $`P_n(m)`$ 代替。对移位，045 第 3 节已给出 $`|\mathfrak S(v)-M_m(v)/m|`$ 的平均为 $`O(1/h)`$。剩下的只是移位中的实零点修正。

## 3. 稀少移位按乘法阶计权

若有保留的零点，记 $`b_v=d/(d,v)`$。由 $`\theta_d`$ 的乘积式，$`|\theta_d(v)|\ll b_v^{-1/2}`$，因为 $`p-2\ge\sqrt p`$ 对 $`p\ge5`$ 成立，非平方自由的 $`b_v`$ 贡献为零。$`b_v>H^4`$ 的项逐个贡献 $`O(h/H^2)`$。

对每个固定符号，令 $`I`$ 为 $`b_v\le H^4`$ 的指数集合，$`\delta=|I|/L_m`$。对其中 $`i< j`$，$`d`$ 的奇数部分 $`d_o`$ 满足

```math
 \frac{d_o}{(d_o,b_{m\pm2^i}b_{m\pm2^j})}
 \ \mid\ 2^{j-i}-1 .
```

左边整除两移位之差且为奇数。由 058 第 5 节和 [038](038-arc-exception.md) 给出的 $`d_o\ge d/8`$，可知 $`\log d_o/h\to\infty`$。所以 $`j-i\ge(\log d_o-8h)/\log 2`$，从而 $`\delta=o(1/h)`$。

现在对 $`i\in I`$ 求 $`W(v)=v/\varphi(v)`$ 的和，分母仍取全部 $`L_m`$。由 045 第 2 节，写 $`w(g)=\mu(g)^2/\varphi(g)`$，对奇数 $`g`$ 令 $`r_g`$ 为 2 模 $`g`$ 的阶，$`r_1=1`$，则

```math
 W(v)=2\sum_{\substack{g\mid v\\g\ {\rm odd}}}w(g),\qquad
 \sum_{g\ {\rm odd},\ r_g\le R}w(g)\ll\log(2R).
```

取 $`Z=\exp(H^{1/4})`$。由 045 的除数对数矩，$`g>Z`$ 的尾部逐项 $`O(h^3/(\log Z)^2)`$。在 $`g\le Z`$ 中，按 $`r_g\le h`$ 和 $`r_g>h`$ 分开。前者的整除频率用 $`\delta`$，后者用 $`1/r_g+1/L_m`$。对大于 $`h`$ 的阶分倍增区间，得到

```math
 \begin{aligned}
 \frac1{L_m}\sum_{i\in I} W(m\pm2^i)
 &\ll \frac{h^3}{(\log Z)^2}+\delta\log(2h)
 +\sum_{j\ge0}\frac{\log(2^{j+2}h)}{2^jh}
 +\frac{\log Z}{L_m}\\[3pt]
 &\ll k/h .
 \end{aligned}
```

最后一项用了 $`\sum_{g\le Z}w(g)\ll\log Z`$。由于 $`\mathfrak S(v)\le W(v)`$，这给出所需的移位修正平均，证明 (1) 第一式。

## 4. 对两个长度分别作 Bessel 估计

在 [054](054-residue-energy.md) 取 $`D=1`$，将 $`H^{200}`$ 换成 $`Q`$。这里 $`H^{200}\le Q\le n^{1/8}`$ 最终成立。用分母上限 $`N=\lfloor n/Q\rfloor`$ 的 Dirichlet 逼近，圆上可取距离至多 $`1/(q(N+1))`$ 的既约分数。将 $`0,\alpha,\ldots,N\alpha`$ 环排，最短间隔不超过 $`1/(N+1)`$ 即得。因此辅助弧外必有 $`Q< q\le n/Q`$ 和 $`|\alpha-a/q|\le 1/q^2`$。

054 第 3 节的第一类和为 $`O(nH^3/Q)`$，第 4 节式 (6) 括号为 $`O(1/Q)`$。合并 $`O(H)`$ 个块时平方界付出 $`O(H^2)`$，故

```math
 \sup_{\mathcal M^c}|S|^2\ll n^2H^5/Q,\qquad
 \int_0^1|S|^2\ll nH .
```

因 $`L_m`$ 在这一区间至多取两个值，分别固定一个长度，令 $`K`$ 为相应余弦平均。用 $`|1-K|\le2`$，函数 $`\mathbf1_{\mathcal M^c}(1-K)S^2`$ 的平方模积分至多为上述两界之积的 4 倍。对每个长度取 Bessel 界，再除以 $`m^2\ge n^2`$，即得 (1) 第二式。对平方和取阈值 $`1/H`$ 得例外数界。

## 5. 核验范围

[Exterior.lean](../lean/Exterior.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Exterior.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.Exterior.bessel | 从单位区间 Parseval 得有限组整数频率的 Bessel 界 |
| BOC.Exterior.two | 允许每个频率独立选择两种被积函数之一，得到两倍的共同上界 |
| BOC.Exterior.count | 从平方和与阈值推导项数上界 |
| BOC.Exterior.budget | 代入具体幂次计算例外数 |
| BOC.Exterior.sparse | 对稀少移位的权按阶分成两个范围 |

素数和界、具体移位估计与 (1) 为纸面证明。下一步检验某个中心的负修正能否在同一余类的许多偶数上重现。例外集仍可能包含指定的偶数，冻结命题未证。
