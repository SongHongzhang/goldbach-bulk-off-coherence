# 068 · 两端导子与中心的最大公因数必须相同

2026-12-14 · [题面](../README.md) · [前一篇](067-incomplete-beta.md) · [Lean](../lean/ConductorBlocks.lean)

对 [067](067-incomplete-beta.md) 留下的低虚部零点，可以先按导子与和数的最大公因数分组。不同组相互作用的系数严格为零。每组内只需保留导子除以这个公因数后商很小的项。由此得到带固定幂次弧外平方和界的逐点公式。

## 1. 精确分组

设 $`m`$ 为偶数，$`\chi,\psi`$ 为本原特征，导子分别为 $`d,f`$。置

```math
 L=\mathrm{lcm}(d,f),\quad r=(L,m),\quad b=L/r,\quad
 g=\mathrm{cond}(\chi_L\psi_L).
```

下标表示诱导到模 $`L`$。若 [065](065-unit-average.md) 的完整系数 $`\mathcal K_m(\chi,\psi)`$ 非零，则

```math
 (d,m)=(f,m)=r.
 \qquad (1)
```

事实上，065 式 (3)、(5) 给出 $`g\mid b`$。在模 $`L`$ 的单位群上写 $`\psi_L=\chi_L^{-1}(\chi_L\psi_L)`$，得 $`f\mid\mathrm{lcm}(d,g)`$。于是 $`L\mid db`$。用 $`L=rb`$ 约去 $`b`$，得 $`r\mid d`$。又 $`d\mid L`$，所以 $`(d,m)=r`$。另一侧对称。

例如 $`d=15,f=35,m=42`$ 时，两端公因数分别为 3 和 7，该对必消失。两端公因数相同仍可能消失，(1) 只给出必要条件。

## 2. 统一记号及纸面结论

同 [066](066-conductor-gap.md)、067 取 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$，沿用同一组辅助弧 $`\mathcal M(Q)`$ 和指标集 $`\mathcal I_0`$。其中 $`n^\delta\le Q\le n^{2\delta}`$。每个零点满足

```math
 H(1-\Re\rho_i)\le14k,\qquad |\Im\rho_i|\le h^{24}.
```

按 [059](059-exterior.md) 取充分小的固定 $`\eta>0`$，令 $`Y_0=\exp(\eta H/k)`$、$`B=h^{24}`$。导子不超过 $`Y_0`$ 的表项中，除极点外至多有一个实特征的实单零点。沿用 059 的 $`P_n(m)`$，包括这个可能的实零点修正，原题的主弧范围未变。

对 $`r\mid m`$ 定义

```math
 \mathcal A_r(m)=\{i\in\mathcal I_0:
 d_i>Y_0,\ (d_i,m)=r,\ d_i/r\le B\}.
```

从 067 式 (1) 中取出这些组的贡献

```math
 \begin{aligned}
 R_n(m)&=\Re\sum_{r\mid m}\sum_{i,j\in\mathcal A_r(m)}
 \mathcal K_m(\chi_i,\chi_j)\,V_{ij}(m),\\[3pt]
 V_{ij}(m)&=\mathrm B(\rho_i,\rho_j)m^{\rho_i+\rho_j-2}.
 \end{aligned}
 \qquad (2)
```

两端均为零点，所以两个负号相消。记 $`E_n^{(Q)}(m)`$ 为在本篇 $`\mathcal M(Q)`$ 以外用 $`1-K_m`$ 和 $`S^2`$ 取的归一化实系数，定义见 059 第 1 节。对每个 $`n\le m\le2n`$ 的偶数有

```math
 \begin{aligned}
 J(m)/m&=P_n(m)+R_n(m)+E_n^{(Q)}(m)+O(k/h),\\[3pt]
 \sum_{\substack{n\le m\le2n\\2\mid m}}
 |E_n^{(Q)}(m)|^2&\ll nH^6/Q.
 \end{aligned}
 \qquad (3)
```

这里 $`J(m)`$ 是冻结命题中积分的实部。尤其是 $`R_n(m)`$ 中仅有中心系数，没有移位系数。

## 3. 大导子的奇数部分

[Page 定理，推论 10](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf#page=18) 如 [058 第 2 节](058-density-fourier.md) 所用，给出导子 $`d\le Y_0^2`$ 时至多一个零点。取 $`\eta`$ 足够小即可覆盖上述高度和宽度。若有 $`d\le Y_0`$ 的零点，其余所有零点的导子均大于 $`Y_0^2`$。

对每个 $`d>Y_0`$ 的表项，令 $`d_o`$ 为它的奇数部分。下证

```math
 \log d_o\gg H/k .
 \qquad (4)
```

实本原特征满足 $`d_o\ge d/8`$，由模 8 的平方提升即得，见 [038 第 3 节](038-arc-exception.md)。

对非实特征还可断言导子有一个奇素因子大于 $`\exp(c_1 H/k)`$，其中 $`c_1>0`$ 为充分小的常数。先设有奇素因子，写 $`U=\log\prod_{p\mid d}p`$、$`P=P^+(d)`$。由 [Chang 定理 10](https://math.ucr.edu/~mcc/paper/143%20Char060114.pdf#page=4)，在高度 $`T=2h^{24}`$ 以下，无零点区域的宽度至少是正常数乘

```math
 \min\left\{
 \frac1{\log P},\quad
 \frac{\log U}{U\log(2\log d/U)},\quad
 \frac1{(\log(dT))^{9/10}}
 \right\}.
```

这里 $`U\ge\log3>1`$。当 $`U\le\sqrt H`$ 时第二项 $`\gg1/(\sqrt H h)`$，否则由 $`U\log(2\log d/U)\ll H`$ 得第二项 $`\gg h/H`$。第三项 $`\gg H^{-9/10}`$。因零点与 1 线的距离不超过 $`14k/H`$，只能是第一项足够小。于是 $`\log P\gg H/k`$。

若为纯二次幂，用 [Banks–Shparlinski 定理 3.2](https://arxiv.org/pdf/1605.07553#page=6)，其中取 $`C=1`$，根基为 2，唯一的素因子指数趋于无穷，且 $`T< d`$。非实特征的无零点宽度 $`\gg H^{-2/3}h^{-1/3}`$ 已排除该情形。以上两处都只对非实特征使用。

## 4. 移位中稀少，中心按组保留

对 $`v=m`$ 或 $`v=m\pm2^\ell`$ 考察任一含大导子 $`d>Y_0`$ 的配对。这里的 $`L`$ 始终为两端导子的最小公倍数，令 $`b_v=L/(L,v)`$。由 065 式 (6) 取指数损失 $`1/6`$，

```math
 |\mathcal K_v|\ll h b_v^{-1/3}.
```

若 $`b_v>B`$，这一项至多为 $`O(h^{-7})`$。又 $`d/(d,v)\mid b_v`$，因为 $`d\mid L\mid b_v v`$。当 $`b_v\le B`$ 时，(1) 要求两端导子写成同一个 $`(L,v)`$ 乘以不超过 $`B`$ 的正整数。

固定一个移位符号，若 $`i< j`$ 都有 $`b_{m\pm2^\ell}\le B`$，则 $`d_o`$ 整除两个移位之差乘以这两个 $`b`$ 的积。消去二次幂后有

```math
 d_o\le B^2(2^{j-i}-1).
```

由 (4)，有 $`j-i\gg H/k`$。在题面的 $`L_m\asymp H`$ 个指数内，每对特征每个符号至多有 $`O(k)`$ 个这样的移位。故系数绝对值的移位平均为

```math
 \ll h^{-7}+hk/H\ll h^{-7}.
```

这是对固定配对的一致界。由 066 的权 $`a_i=s_i n^{\rho_i-1}`$ 和 067 的实部范围，对所有相关 $`v`$ 有 $`|V_{ij}(v)|\ll |a_i a_j|`$、$`\sum_i|a_i|\ll1`$，且 $`v/m\ll1`$。所以全部含大导子的移位项共可删去，误差仍为 $`O(h^{-7})`$。

在中心，含大导子和极点的配对若非零，则由 (1) 有 $`r=1`$，故 $`b_m\ge d>B`$。若另一端是小导子零点，大导子超过 $`Y_0^2`$，而 $`r\le Y_0`$，仍有 $`b_m>B`$。两端都大的配对由 (1) 分组，任一端的商超过 $`B`$ 时删去。剩余恰可用 (2) 计算。保留的组内允许 $`b_m>B`$，无需反向断言两端商都小就推出 $`b_m\le B`$。

剩余的极点和小导子零点部分按 [058 第 5 节](058-density-fourier.md) 与 059 第 2、3 节计算，连同冻结主弧、端点和权重截断得到 $`P_n(m)+O(k/h)`$。平方和界见 066 第 4 节及 059 第 4 节，得 (3)。

## 5. 核验范围

[ConductorBlocks.lean](../lean/ConductorBlocks.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ConductorBlocks.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ConductorBlocks.common | 从乘积导子整除条件得到共同的最大公因数 |
| BOC.ConductorBlocks.block | 直接从模最小公倍数上的非零 Gauss 和推出 (1) |
| BOC.ConductorBlocks.spacing | 两个符号下，两个有效指数之间的间距下界 |
| BOC.ConductorBlocks.count | 由间距得到整数区间内的个数上界 |

完整系数与 Gauss 和的联系、零点排除及 (3) 的合并为纸面推导。下一步考察在给定余类上平均时能单独检测到哪些组。逐个中心上的负贡献与弧外项仍未控制，冻结命题未证。
