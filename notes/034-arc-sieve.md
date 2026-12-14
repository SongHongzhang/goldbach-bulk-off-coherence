# 034 · 大分母上先合并分子相位

2026-12-14 · [题面](../README.md) · [前一篇](033-rational-twist.md) · [Lean](../lean/ArcSieve.lean)

[033](033-rational-twist.md) 算出了分母不超过任意固定对数幂的主项。这里把分母和弧宽的参数都推到 $`m^{1/300}`$，但必须查看 $`m/k`$ 约分后的分母。这个限制来自对分子的求和。下文的纸面估计不要求莫比乌斯消去，也不要求余因子与分母互素。

## 1. 逐和数的结论

写 $`H=\log m`$，$`\alpha=1/100`$，$`Q=m^{1/300}`$。在 033 的 $`T_a`$ 中允许给素数任意系数 $`A_p`$，给余因子任意系数 $`B_u`$，模均至多 1。

```math
 T_a(t)=\frac Hm\sum_{m^\alpha < p\le m^a} A_p
 \sum_{m^\alpha\le u\le m/p}B_u e(pu t).
```

这里 $`p`$ 是素数，$`u`$ 是整数，$`\alpha\le a\le1-\alpha`$。另一列 $`T_b`$ 允许用不同的系数。对每个 $`1\le k\le Q`$ 取任意可测集 $`E_k\subset[-Q,Q]`$。置

```math
 n_k=\frac{k}{(k,m)},\qquad
 I_k=\sum_{c\bmod k,\ (c,k)=1}e(-mc/k)
 \int_{E_k} T_a(c/k+t/m)T_b(c/k+t/m)e(-t)\,dt .
```

对充分大的 $`m`$ 和 $`1\le Z\le Q`$，有

```math
 \boxed{\displaystyle
 \sum_{k\le Q,\ n_k\ge Z}|I_k|\ll H^9 Z^{-1/2}.}
 \qquad (1)
```

每个分母上先求完分子才取模。同一个 $`E_k`$ 用于该分母所有分子。弧互不相交，$`dt`$ 已经包括 033 归一化中的 $`m`$。

例如，取 $`Z=H^{24}`$，得到 $`O(H^{-3})`$。再用 033 处理 $`k\le Z`$ 的整段 $`|t|\le Z`$。对 032 的检验只须保留以下三部分的和。

- 所有 $`k\le Q`$、$`|t|\le Q`$ 的弧以外。
- $`k\le Z`$ 的弧上 $`Z< |t|\le Q`$ 的部分。
- $`Z< k\le Q`$ 且 $`n_k< Z`$ 的弧。此时 $`k=g n_k`$，其中 $`g\mid m`$。

这里不要求每部分单独有界。第三类至多有 $`Z\tau(m)=m^{o(1)}`$ 个分母，但没有按个数忽略它们。移位仍用各自的 $`m`$，所有界对两种余因子权和全部参数一致。

## 2. 先在单位群上变换

写 $`G_k=(\mathbb Z/k\mathbb Z)^\times`$，$`\phi_k=|G_k|`$。对全部群特征 $`\chi`$，包括非本原特征，置

```math
 D_{k,\chi}(t)=\frac1{\phi_k}\sum_{c\in G_k}
 \overline{\chi(c)} T_a(c/k+t/m),\qquad
 M_{a,k}=\sum_\chi\|D_{k,\chi}\|_{L^2[-Q,Q]}.
```

关键估计是

```math
 \sum_{k\le Q}\phi_k M_{a,k}^2\ll H^8.
 \qquad (2)
```

要看它如何推出 (1)，将任意群特征 $`\eta`$ 延为模 $`k`$ 上非单位处取零的函数。其加法傅里叶和在 $`m`$ 处的模，沿 $`mG_k`$ 恒定。这个轨道有 $`\varphi(n_k)`$ 个元素，因为模 $`k`$ 的单位群满射到模 $`n_k`$ 的单位群，后者可由中国剩余定理逐素数幂提升。由有限 Parseval

```math
 \left|\sum_{c\in G_k}\eta(c)e(-mc/k)\right|
 \le\sqrt{\frac{k\phi_k}{\varphi(n_k)}}
 \ll \frac{H\phi_k}{\sqrt{n_k}} .
 \qquad (3)
```

最后只用了 $`j/\varphi(j)\ll 1+\log j`$。对两列反演，取 $`\eta`$ 为两个特征的乘积，积分用 Cauchy 得
$`|I_k|\ll H\phi_k M_{a,k} M_{b,k}/\sqrt{n_k}`$。对 $`k`$ 再用一次 Cauchy 即得 (1)。若 $`k\mid m`$，平凡特征的和确实为 $`\phi_k`$。

## 3. 一个模数上的素数列，全部模数上的余因子列

在 $`P\le p<2P`$，$`U\le u<2U`$ 的一个块上工作。两列各自的端点已放入系数。可从 $`m^\alpha`$ 开始倍增，故 $`P,U\ge Q^3`$。只保留 $`y=PU/m\le1`$ 的块。先分离两个变量，定义

```math
\begin{aligned}
 P_{k,\chi}(v)&=\sum_p A_p\chi(p)(p/P)^{iv},\\[3pt]
 U_{k,\chi}(v)&=\frac1{\phi_k}\sum_{c\in G_k}\overline{\chi(c)}
   \sum_u B_u e(cu/k)(u/U)^{iv}.
\end{aligned}
```

因为 $`p>Q`$，把 $`c`$ 换成 $`cp`$ 是置换。分子变换后，带乘积相位 $`(pu/(PU))^{iv}`$ 的块正好分成这两列的乘积，第二列无须排除任何 $`u`$。暂时没有插入 $`pu\le m`$ 和 $`e(tpu/m)`$，第 4 节将一次恢复两者。

对 $`L\ge1`$ 有

```math
\begin{aligned}
 \sup_{k\le Q}\sum_\chi\int_{-L}^L |P_{k,\chi}(v)|^2dv
 &\ll P(P+QL),\\[3pt]
 \sum_{k\le Q}\phi_k\sum_\chi\int_{-L}^L|U_{k,\chi}(v)|^2dv
 &\ll U(U+Q^2L).
\end{aligned}
\qquad (4)
```

给出证明。对 $`N\le j<2N`$ 上的任意复系数，先用长度 $`1/L`$ 的区间在对数轴上截短，

```math
 \int_{-L}^L\left|\sum_j b_j(j/N)^{iv}\right|^2dv
 \ll L^2\int_{\mathbb R}
 \left|\sum_{|\log(j/N)-x|\le1/(2L)} b_j\right|^2dx .
```

这是实线 Plancherel，因为区间的傅里叶变换在 $`|v|\le L`$ 上模长至少为常数乘 $`1/L`$。固定 $`x`$ 时，所选整数落在长度 $`O(N/L+1)`$ 的区间中。

- 第一列固定 $`k`$，由群特征正交，各同余类内用 Cauchy，代价至多 $`\phi_k(1+O(P/(kL)))\ll k+P/L`$ 乘所选系数平方和。
- 第二列先由群 Parseval 将 $`\phi_k\sum_\chi`$ 换为 $`\sum_{c\in G_k}`$。所有既约分数间距至少 $`Q^{-2}`$，用 [Harcos 所列的加法大筛定理 1](https://www.renyi.hu/~gharcos/large_sieve.pdf#page=1)，代价 $`O(Q^2+U/L)`$ 乘所选系数平方和。

每个整数在 $`x`$ 上出现的长度恰为 $`1/L`$，故得 (4)。进而对 $`\chi,v`$ 同时用 Cauchy，得到

```math
 \left(\sum_{k\le Q}\phi_k
  \left(\sum_\chi\int_{-L}^L |P_{k,\chi}(v)U_{k,\chi}(v)|\,dv\right)^2
 \right)^{1/2}
 \ll PU\sqrt{(1+QL/P)(1+Q^2L/U)} .
 \qquad (5)
```

正是先取素数列在单个模数上的上界，才使另一列能直接对所有分母使用加法大筛。

## 4. 恢复完整弧宽与尖截点

取固定光滑紧支撑函数 $`\rho`$，在 $`[0,\log 4]`$ 上为 1。再取光滑非增的 $`\theta`$，在 $`(-\infty,0]`$ 上为 1，在 $`[1/2,\infty)`$ 上为零。令

```math
 f(w)=\rho(w)\theta(m(ye^w-1)),\qquad
 K(t,v)=\frac1{2\pi}\int_{\mathbb R} f(w)e(tye^w)e^{-ivw}\,dw .
```

取 $`w=\log(pu/(PU))`$ 时，因 $`pu`$ 为整数，$`f(w)=\mathbf1_{pu\le m}`$ 精确成立。傅里叶反演后，这个块对 $`D_{k,\chi}(t)`$ 的贡献为

```math
 \frac Hm\int_{\mathbb R} K(t,v)P_{k,\chi}(v)U_{k,\chi}(v)\,dv .
```

所需的三个上界为

```math
 \|K(\cdot,v)\|_{L^2[-Q,Q]}\ll
 \begin{cases}
 y^{-1/2} & \text{all } v,\\[3pt]
 \sqrt Q/|v| & |v|\ge C Q,\\[3pt]
 \sqrt Q\,m^3/|v|^3 & |v|\ge m^3 .
 \end{cases}
 \qquad (6)
```

第一行把 $`ye^w`$ 作为新变量，导数在支撑上与 $`y`$ 同阶，直接用 Plancherel。第二行取 $`C`$ 足够大，相位导数 $`2\pi tye^w-v`$ 单调且模长至少 $`|v|/2`$，振幅总变差有固定上界，分部积分一次即可。第三行对 $`f(w)e(tye^w)`$ 求三次导数，积分绝对值至多 $`O(m^3)`$。

对 (2) 左边的平方根用三角不等式，先在 $`t`$ 的二次范数内取出核的上界，再用 (5)。

- 在 $`|v|\le C Q`$，因 $`P,U\ge Q^3`$，所得至多 $`O((H/m)PU y^{-1/2})=O(H\sqrt y)`$。
- 在 $`C Q< |v|\le m^3`$，每个 $`L< |v|\le2L`$ 的代价至多
  $`O(Hy\sqrt Q(1+L/Q)/L)=O(Hy/\sqrt Q)`$。共 $`O(H)`$ 个块。
- 在 $`|v|>m^3`$，改用 $`\sqrt Q\,m^3/L^3`$ 代替 $`\sqrt Q/L`$，得到可求和的几何级数。

所以每对 $`P,U`$ 至多付出 $`O(H^2)`$。共 $`O(H^2)`$ 对，平方后即得 (2)。

## 5. 核验范围与余下的相位

[ArcSieve.lean](../lean/ArcSieve.lean) 在 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 下严格通过，公理限于标准三项。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ArcSieve.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ArcSieve.rotate | 乘以群元素后特征系数的变化 |
| BOC.ArcSieve.factor | 有限群上将第一列从分子变换中分离 |
| BOC.ArcSieve.mixed | 一列逐模控制、另一列整体控制的有限 Cauchy 界 |
| BOC.ArcSieve.density | 约分后的分母乘公因子还原原分母 |
| BOC.ArcSieve.scale | 两列尺度与大筛项的比较 |

解析估计 (1)–(6) 尚未形式化。对 $`n_k`$ 小的情形，(3) 虽弱，但分子的加法相位只经由模 $`n_k`$ 的单位群。下一步检查哪些特征对能通过这个限制，以及二次幂移位平均能否限制其总贡献。冻结命题未证。
