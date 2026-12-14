# 091 · 在宽弧上截短零点表

2026-12-14 · [题面](../README.md) · [宽弧定义](090-windows.md) · [Lean](../lean/WideSpectrum.lean)

[067](067-incomplete-beta.md) 在一组较小的辅助弧上保留低虚部零点。现在将分母扩到 $`P=n^{0.07}`$，同时将半径扩到 $`6n^{-0.43}/q`$。最宽的弧需要处理高度超过 $`\sqrt n`$ 的零点。对这些零点全部取绝对值，下文的密度估计只能给出增长的单端上界。下面分两步处理，先在每条特征内估算平方积分，再对两端同时出现的频率使用卷积。

## 1. 逐点公式

取 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$。固定 $`C>0`$，令 $`m`$ 为满足 $`|m-n|\le C\sqrt n`$ 的偶数。沿用 [057 式 (1)](057-lifted-pairs.md) 的算术系数，写

```math
 C_{\le P}(\chi,\psi;m)=\sum_{q\le P}C_q(\chi,\psi;m).
```

对所有导子 $`d_i\le P`$ 的本原特征 $`\chi_i`$，按重数列出以下零点 $`\rho_i=\beta_i+\mathrm i\gamma_i`$，记符号为 $`s_i=-1`$。

```math
 H(1-\beta_i)\le 22k,\qquad |\gamma_i|\le h^{24}.
```

再加入导子 1 的极点 $`\rho_i=1`$，符号 $`s_i=1`$。采用题面素数和与 090 的宽弧，纸面结论为

```math
 \begin{aligned}
 &\frac1m\int_{\mathcal W} S_n(\alpha)^2 e(-m\alpha)\,d\alpha\\[3pt]
 &=\sum_{i,j}s_i s_j\, C_{\le P}(\chi_i,\chi_j;m)
 \mathrm B(\rho_i,\rho_j)m^{\rho_i+\rho_j-2}
 +O_C(h^{-6}).
 \end{aligned}
 \qquad (1)
```

系数仍在 $`P`$ 截断。这里没有选择 [066](066-conductor-gap.md) 所用的导子间隙，因此不把一般配对直接延伸到全部分母。

## 2. 光滑化和逐特征公式

令 $`y=n^{-0.001}`$，取光滑函数 $`0\le w\le1`$，支撑在 $`[y,1]`$，在 $`[2y,1-y]`$ 上为 1，两端单调过渡，$`w^{(j)}\ll_j y^{-j}`$。将素数权换为 $`\Lambda(l)w(l/n)`$。由 Parseval 和 Cauchy，这在 (1) 左边损失 $`O((\sqrt y+n^{-1/4})H^2)`$。其中素数高次幂及 $`p^3\le n`$ 的素数共 $`O(\sqrt n)`$ 项。

分母按 $`Q\le q<2Q`$ 倍增分段，始终要求 $`q\le P`$。置

```math
 V_q=6n^{0.57}/q,\quad T=n^{0.58}/Q,\quad
 \alpha=a/q+v/n,\quad |v|\le V_q .
```

先将光滑和除以 $`n`$，考察对既约分子及分母求和、对 $`v`$ 积分的平方范数。其平方为 $`O(H^2)`$，因为弧不重叠且 $`dv=n\,d\alpha`$。所以在这个范数中有固定幂次节省的误差，在 (1) 中也有幂次节省。

先删掉 $`(l,q)>1`$ 的项，归一化后逐点至多 $`O(H^2/n)`$。按模 $`q`$ 的特征展开，分子 $`a`$ 上的基函数和本原特征和分别为

```math
 \frac{\tau(\overline{\chi_q})}{\varphi(q)}\chi(a),
 \qquad F_\chi(v)=\frac1n\sum_l\Lambda(l)w(l/n)\chi(l)e(lv/n).
```

这里 $`\chi`$ 的导子 $`d\mid q`$，$`\chi_q`$ 是诱导特征。把系数和中原来的 $`\chi_q(l)`$ 换成 $`\chi(l)`$ 每条也只差 $`O(H^2/n)`$。下文使用的正交等式为

```math
 \sum_{a\bmod q}^{*}\left|\sum_{\chi}
 \frac{\tau(\overline{\chi_q})}{\varphi(q)}\chi(a)E_\chi(v)\right|^2
 =\sum_{\chi}\frac{|\tau(\overline{\chi_q})|^2}{\varphi(q)}
 |E_\chi(v)|^2 .
 \qquad (2)
```

这里 $`\chi`$ 遍历导子整除 $`q`$ 的本原特征。各权至多 $`d/\varphi(q)\ll h`$，所以前述两种误差均有幂次节省。

记 $`I_s(v)=\int_0^\infty w(x)x^{s-1}e(vx)\,dx`$。取 $`a_\chi\in[0.10,0.11]`$、$`T_\chi\in[T,T+1]`$，在同一分母段内每条本原特征共用同一条轮廓。适当选择后有

```math
 F_\chi(v)=\mathbf1_{d=1} I_1(v)-
 \sum_{\substack{\beta>a_\chi\\|\gamma|< T_\chi}}
 n^{\rho-1}I_\rho(v)+O(n^{-0.31}H^3/Q).
 \qquad (3)
```

为说明误差，先在实部 $`1+1/H`$ 上对 $`-(L'/L)(s,\chi)n^{s-1}I_s(v)`$ 用 Mellin 反演。实部 $`0.10\le \sigma\le1+1/H`$ 时有 $`I_s\ll1`$。对 $`|\Im s|\ge T`$，在对数变量上分部积分 $`j`$ 次得到

```math
 |I_s(v)|\ll_j ((1+|v|+y^{-1})/|\Im s|)^j.
```

故原竖线尾积分及下述横边积分可任意省幂，原线上绝对收敛的对数导数为 $`O(H^2)`$。

将 [058 第 3 节](058-density-fourier.md) 的圆盘半径依次换为 $`1.99,1.97,1.95,1.92`$。中心为 $`2+it`$，最外圆盘仍在实部为正的区域内。照该节用 Jensen 公式、除去零点及对数导数估计，最内圆盘上有

```math
 \frac{L'}L(s,\chi)=
 \sum_{|\rho-(2+it)|\le1.95}\frac1{s-\rho}
 -\frac{\mathbf1_{d=1}}{s-1}+O(H).
```

每个圆盘只含 $`O(H)`$ 个所列零点。用固定小步长覆盖垂直区间，在两端避开各零点纵坐标的 $`H^{-2}`$ 邻域选取同一个 $`T_\chi`$，两条横边上对数导数为 $`O(H^3)`$。在实部 $`[0.10,0.11]`$ 的长矩形上，对数导数模长的面积积分为 $`O(TH)`$，因为 $`|s-\rho|^{-1}`$ 在每个固定半径圆盘上面积可积且积分一致有界。因此可选不经过零点的直线 $`\Re s=a_\chi`$，其上相应线积分为 $`O(TH)`$。移线后新竖边贡献 $`O(n^{-0.89}TH)`$，极点和零点留数给出 (3)。这条路径始终远离原点。

按 (2) 对 (3) 的误差求平方和，单段至多为

```math
 n^{o(1)} Q^2 (n^{0.57}/Q)(n^{-0.31}/Q)^2
 = n^{-0.05+o(1)}/Q .
```

## 3. 对实部不超过 0.99 的项估计平方和

使用 [Drappeau、Granville 和 Shao 命题 5.3](https://drappeau.perso.math.cnrs.fr/documents/smoothfuncAP-35.pdf#page=16) 所列的 Huxley–Jutila 无对数密度界。对 $`0\le u\le1/2`$、$`D,U\ge1`$，所有导子至多 $`D`$ 的本原特征在 $`\beta>1-u`$、$`|\gamma|\le U`$ 中的零点总数按重数为

```math
 \ll (D^2U)^{(5/2)u}.
 \qquad (4)
```

取 $`D=2Q`$、$`U=T+1`$，有 $`D^2U\ll n^{0.65}`$。将 $`u=1-\beta`$ 按长度 $`1/H`$ 分段，在右端点用 (4)，可将分段取为左闭右开。对 $`0.50< \beta\le0.99`$ 有

```math
 \sum_\rho n^{2\beta-2}
 \ll H\max_{0.01\le u\le0.50} n^{(1.625-2)u}
 \ll H n^{-0.00375}.
```

对 $`\beta\le0.50`$，按第 2 节的圆盘计数，全部相关零点至多 $`O(Q^2TH)`$，每项至多 $`n^{-1}`$。

固定一条本原特征，用 Plancherel 对 $`v`$ 的全线平方积分展开。任意两个零点给出的 Gram 矩阵元满足

```math
 \left|\int_y^1 w(x)^2 x^{\rho+\overline{\rho'}-2}\,dx\right|
 \ll \frac{y^{-1}}{1+|\gamma-\gamma'|}.
```

小高度差直接积分 $`x^{-2}`$，大高度差在对数变量上分部积分一次，振幅 $`w(x)^2 x^{\beta+\beta'-1}`$ 的变差至多 $`O(y^{-1})`$。一条特征在每个单位高度区间只有 $`O(H)`$ 个相关零点，故绝对行和为 $`O(y^{-1}H^2)`$。用 $`2|ab|\le |a|^2+|b|^2`$，再用 (2)。同一本原特征在本段所有分母上的放大至多为

```math
 \sum_{d\mid q,\ Q\le q<2Q}d/\varphi(q)\ll h.
```

于是删去 $`\beta\le0.99`$ 所付的平方范数，在全部分母上至多为 $`n^{-0.00275+o(1)}`$。这里先在单个特征内使用行和，避免把特征个数再乘回去。

## 4. 高虚部在两端卷积时消失

对 $`\beta>0.99`$ 的项，(4) 给出每段单端权和

```math
 1+\sum_\rho n^{\beta-1}\ll
 H\max_{0\le u\le0.01} n^{(1.625-1)u}\ll H n^{0.00625}.
 \qquad (5)
```

将剩余项代入平方，先求分子和得到 $`C_q`$。对固定配对，由 [057 式 (2) 的证明](057-lifted-pairs.md) 有 $`\sum_{q\le P}|C_q|\ll h`$，其中允许只取一部分分母。

置 $`t=m/n`$、$`\Gamma=\max(|\gamma|,|\gamma'|)`$。对应的积分为

```math
 \int_{-V_q}^{V_q} I_\rho(v) I_{\rho'}(v)e(-tv)\,dv
 \ll H(1+\Gamma)^{-1/3}.
 \qquad (6)
```

沿用 [067 第 2、3 节](067-incomplete-beta.md)。把两端函数在和为 $`r\in(0,2]`$ 处卷积，换元 $`x=rz`$，抽出模长有界的 $`r^{\rho+\rho'-1}`$ 后，Beta 被积函数只多出 $`w(rz)w(r(1-z))`$。其上界和变差一致有界。067 对任意子区间的估计经分部积分仍适用。最后对截断频率核取绝对积分只花费 $`O(\log(2V_q))`$，得到 (6)。

因此，任一端高度超过 $`n^{0.1}`$ 的所有配对贡献至多为

```math
 n^{2\cdot0.00625-0.1/3+o(1)}=n^{-1/48+o(1)} .
```

这里按分母段分别用 (5)，倍增段个数吸收到指数余项中。

## 5. 低虚部与端点

剩下的零点高度在每一段都低于 $`T`$。现在对 (4) 取 $`D=P`$、$`U=n^{0.1}`$。密度指数从 $`1.625u`$ 降为 $`0.6u`$，所以按 $`H(1-\beta)`$ 的单位区间求和得到

```math
 1+\sum_\rho n^{\beta-1}\ll1,\qquad
 \sum_{H(1-\beta)>22k} n^{\beta-1}\ll e^{-0.4\cdot22k}=h^{-8.8}.
```

可对所有低虚部配对统一补齐频率。振幅 $`w(x)x^{\rho-1}`$ 的变差为 $`O(y^{-1}(1+|\gamma|))`$，故补尾误差至多 $`O(n^{0.202}/V_q)`$，而 $`V_q\ge6\sqrt n`$。傅里叶反演给出和为 $`t`$ 处的完整卷积。因 $`t=1+O_C(n^{-1/2})`$，换元后去掉两端光滑因子只影响 $`z`$ 在 0、1 附近各 $`O_C(y)`$ 的区间，绝对误差为 $`O_C(y^{0.99})`$。所得为

```math
 t^{\rho+\rho'-1}\mathrm B(\rho,\rho').
```

补尾和去权的误差合计仍有幂次节省。完整 Beta 在这里一致有界，且由 067 在 $`\Gamma>h^{24}`$ 时为 $`O(h^{-8})`$。连同 $`\sum |C_q|\ll h`$，可删去表外剩余项，总误差 $`O(h^{-7})`$。最后乘上 $`(n/m)n^{\rho+\rho'-2}`$，即得 (1)。

## 6. 核验范围

[WideSpectrum.lean](../lean/WideSpectrum.lean) 经 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 严格核验，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/WideSpectrum.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.WideSpectrum.gram | 有限复矩阵的绝对行和控制二次型 |
| BOC.WideSpectrum.middle | 第 3 节平方范数的指数比较 |
| BOC.WideSpectrum.high | 第 4 节两端权和与高度衰减的比较 |
| BOC.WideSpectrum.low | 第 5 节低高度权的指数 |

密度定理是文献输入，轮廓、积分及完整公式为纸面推导。下一步检验在固定正步数的移位平均中是否能删去全部零点配对。冻结命题还要求处理中心项和宽弧外的带符号系数。
