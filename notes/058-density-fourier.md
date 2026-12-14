# 058 · 用无对数因子的零点密度估计扩大主弧

2026-12-14 · [题面](../README.md) · [前一篇](057-lifted-pairs.md) · [Lean](../lean/DensityFourier.lean)

[057](057-lifted-pairs.md) 需要把所有本原特征的傅里叶误差范数相加。本篇用 Gallagher 无对数因子零点密度估计完成这一步。每个零点的贡献先在整条频率轴上用 Plancherel 估计，再对零点求和。由此在比 [055](055-residue-main.md) 的附加分母大得多的范围内，得到每个和数都适用的辅助主弧公式。

## 1. 参数与结论

固定 $`A\ge1`$。记 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$。取充分小的常数 $`\eta=\eta(A)>0`$，置

```math
 Y=\exp(\eta H/k),\qquad X=2(A+5)k .
```

只考虑 $`n`$ 充分大时的结论。在导子 $`d\le Y`$ 的全部本原特征中，检查是否存在实零点 $`\beta`$ 满足 $`0<(1-\beta)H\le X`$。至多有一个，若有则所属特征 $`\xi`$ 为实本原特征。选择

```math
 Q=\begin{cases}
 Y^2,&\text{有这样的零点},\\[3pt]
 Y,&\text{没有这样的零点}.
 \end{cases}
```

令 $`\mathcal M`$ 为单位圆上分母 $`q\le Q`$ 的全部既约分数周围半径 $`Q/n`$ 的弧并，$`S(\alpha)=\sum_{p\le3n}(\log p)e(p\alpha)`$，其中 $`p`$ 为素数。则对每个 $`n/2\le m\le3n`$ 的偶数，一致地有

```math
 \begin{aligned}
 \frac1m\int_{\mathcal M} S(\alpha)^2 e(-m\alpha)\,d\alpha
 &=\mathfrak S(m)\big(1+K_*(m)\big)+O_A(h^{-A}),\\[3pt]
 K_*(m)&=\theta_d(m)\,\mathrm B(\beta,\beta)m^{2\beta-2}.
 \end{aligned}
 \qquad (1)
```

无该零点时 $`K_*(m)=0`$。否则 $`b=d/(d,m)`$，$`\theta_d(m)=\xi(-1)\mu(b)\prod_{p\mid b,\ p>2}(p-2)^{-1}`$，$`\mathrm B`$ 为 Beta 函数。这里 $`K_*`$ 是乘在奇异级数上的比例。分母尺度、零点选择及素数范围都与原题的定义分开，原题积分没有被更改。

## 2. 先把所有导子的零点放在同一个计数中

令 $`T=Y^{40}`$。由 [Page 定理，推论 10](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf#page=18)，在全部本原导子 $`d\le Y^2`$、高度 $`|\Im\rho|\le T+1`$ 及 $`(1-\Re\rho)H\le X`$ 的范围内，至多有一个零点，且只能是一个实二次特征的实单零点。这是因为

```math
 \log(Y^2(T+5))\le43\eta H/k
```

最终成立，$`\eta`$ 可按 $`A`$ 取小。因此若第 1 节找到了零点，扩大分母到 $`Y^2`$ 也不会遇到第二个。若未找到，则只算到 $`Y`$，以免另一个导子刚进入分母范围却没有留下足够多的倍数。

以下对导子 $`d\le Q`$ 的全部本原特征计数，带重数。记 $`w_\rho=H(1-\Re\rho)`$。由 [Gallagher 估计，Lemke Oliver 与 Thorner 作者稿式 (1.8)](https://lemkeoliver.github.io/papers/15-AutoLFZDE.pdf#page=4)，对于 $`0\le v\le H/2`$，

```math
 \#\{\rho:|\Im\rho|\le T+1,\ w_\rho\le v\}
 \ll (T+1)^{C v/H}\le \exp(v/4) .
```

在该估计中分母上限和高度上限都可取 $`T+1`$。最后一步只需 $`C\log(T+1)/H\le1/4`$，对充分大 $`n`$ 成立。把 $`w_\rho>X`$ 的零点按单位长度分组，得到

```math
 \sum_{\substack{|\Im\rho|\le T+1,\ \Re\rho\ge3/5\\w_\rho>X}}
 n^{\Re\rho-1}
 \ll\sum_{j\ge0} e^{(X+j+1)/4}e^{-(X+j)}
 \ll e^{-X/2}=h^{-A-5}.
 \qquad (2)
```

只对非空组使用计数界，其上端至多 $`2H/5+1`$。这个估计已经对全部相关特征合计，无需再乘导子的个数。

## 3. 对单个特征取截断显式公式

对本原特征 $`\chi`$，写 $`\delta_\chi`$ 为导子 1 的指示。可以为每个特征分别选 $`3/5\le a_\chi\le7/10`$ 和 $`T\le T_\chi\le T+1`$，使得对于 $`n^{9/10}\le x\le3n`$，

```math
 \sum_{j\le x}\Lambda(j)\chi(j)=
 \delta_\chi x-
 \sum_{\substack{\Re\rho>a_\chi\\|\Im\rho|< T_\chi}}
 \frac{x^\rho}{\rho}
 +O(nY^{-30}).
 \qquad (3)
```

求和中的零点都属于这一条特征。下面说明轮廓和误差，尤其是如何避开靠近 0 的实零点。

令 $`F(s)=L(s,\chi)`$，导子为 1 时用 $`F(s)=(s-1)\zeta(s)`$。取 $`s_0=2+it`$、$`|t|\le T+4`$。由欧拉乘积 $`|F(s_0)|\gg1`$，而在半径 $`1.9`$ 内 $`|F(s)|\le \exp(O(H))`$。后者由非主特征前缀和不超过导子以及分部求和得到。对 $`\zeta`$ 用取整误差的积分表示即可。由 Jensen 公式，半径 $`1.8`$ 内零点数为 $`O(H)`$。

把半径 $`1.7`$ 内的每个零点按重数除去，即将 $`F(s)`$ 乘以各个 $`(s_0-\rho)/(s-\rho)`$。在半径 $`1.8`$ 的圆周上，每个新因子模长至多为 17，故新函数的对数实部上界仍为 $`O(H)`$。它在半径 $`1.7`$ 内无零点，中心处未变。用 Borel–Carathéodory 不等式及 Cauchy 导数估计，在半径 $`1.5`$ 内得

```math
 \frac{F'}F(s)=\sum_{|\rho-s_0|\le1.7}\frac1{s-\rho}+O(H)
```

于非零点处成立。

由单位高度块的计数，实部至少 $`0.3`$、高度至多 $`T+3`$ 的零点共 $`O(TH)`$ 个。故可选 $`a_\chi`$，使它到这些实部的距离至少为 $`1/(TH^2)`$。对顶边和底边，仅需在两端各避开有界长度内的 $`O(H)`$ 个纵坐标，故可选同一个 $`T_\chi`$，使两边的距离均至少 $`H^{-2}`$。在新的竖边、两条横边上分别得到 $`|L'/L|\ll TH^3,H^3`$，主特征的极点与这些边也保持距离。

用 [Tao 讲义命题 12 的截断 Perron 公式](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)，从实部 $`1+1/\log x`$ 移到 $`a_\chi`$，对 $`-L'/L`$ 取留数。原截断及横边误差共 $`O((1+n/T)H^3)`$，新竖边为 $`O(n^{7/10}TH^4)`$。由 $`Y=n^{o(1)}`$ 和 $`T=Y^{40}`$，都可吸收进 (3)。路径没有经过实部小于 $`3/5`$ 的区域。

## 4. 先对零点的傅里叶函数取范数

对 057 第 2 节的 $`F_\chi(v)`$，将 (3) 分部求和。把 $`I_\rho(v)=\int_0^3 x^{\rho-1}e(vx)\,dx`$ 延伸到复数参数。对所有 $`|v|\le Q`$，

```math
 F_\chi(v)=\delta_\chi I_1(v)-
 \sum_{\substack{\Re\rho>a_\chi\\|\Im\rho|< T_\chi}}
 n^{\rho-1} I_\rho(v)+O(Y^{-25}).
 \qquad (4)
```

的确，除以 $`n`$ 后分部求和的误差为 $`O((1+Q)Y^{-30})`$。小于 $`n^{9/10}`$ 的整数绝对贡献 $`O(n^{-1/10}H)`$，去掉素数高次幂代价 $`O(n^{-1/2}H^2)`$。主项积分补到左端 $`x=0`$ 时，每个零点在缩放前的绝对积分至多 $`O(n^{9/10})`$，个数 $`O(TH)`$，因此总误差也合格。

Plancherel 公式给出

```math
 \|I_\rho\|_{L^2[-Q,Q]}^2
 \le\int_0^3 x^{2\Re\rho-2}\,dx
 =\frac{3^{2\Re\rho-1}}{2\Re\rho-1}\ll1 .
```

因为 $`\Re\rho>3/5`$，上界不依赖频率区间的长度或零点的虚部。将 (4) 中主特征的极点和第 1 节可能的一个实零点保留为 057 第 3 节的 $`G`$。对其余零点用三角不等式，再用 (2)，得到

```math
 \mathcal N(F-G)\ll_A h^{-A-5}+Q^{5/2}Y^{-25}
 \ll_A h^{-A-5}.
 \qquad (5)
```

其中 $`Q^{5/2}`$ 是给逐点余项付出的代价，特征至多 $`O(Q^2)`$ 个，积分区间长度的平方根为 $`O(\sqrt Q)`$。没有让这笔代价乘上零点总权。

## 5. 恢复主项

若有保留的实零点，则由 [Siegel 定理，Tao 讲义定理 62](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)，对任意固定 $`B>0`$，最终有 $`d>H^B`$。否则取该定理的指数 $`1/(2B)`$，会与 $`1-\beta\le X/H`$ 矛盾。此处阈值不保证有效。由分母的选择，$`Q/d\ge Y`$，且 $`Y\ge\exp(h^2)`$ 最终成立。没有保留的实零点时，直接用 $`Q=Y`$。

这就满足 057 式 (6) 的条件。由 057 式 (4)、(5) 与本篇 (5)，再将归一化从 $`1/n`$ 换成 $`1/m`$，即得 (1)。这里的结论是逐个 $`m`$ 的辅助主弧公式。辅助弧外仍可能有与主项同阶的单个傅里叶系数。

## 6. 核验范围

[DensityFourier.lean](../lean/DensityFourier.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/DensityFourier.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.DensityFourier.block | 用 Mathlib 的实线 Plancherel 等距，将有限组傅里叶函数的和控制在加权范数之下 |
| BOC.DensityFourier.bins | 给定每个单位区间的权上界，控制任意有限个区间之和 |
| BOC.DensityFourier.choose | 对数截点的指数衰减变换 |
| BOC.DensityFourier.error | 有界主项与小扰动的乘积误差比较 |

零点定理、截断显式公式、具体幂函数的范数、特征合并及 (1) 为纸面证明。下一步在辅助弧外估计例外项数，并与冻结积分的移位组合核对。冻结命题未证。
