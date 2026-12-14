# 094 · 让截断高度随本原导子变化

2026-12-14 · [题面](../README.md) · [宽弧公式](091-wide-spectrum.md) · [Lean](../lean/JointDensity.lean)

固定 $`0<\varepsilon<1/100`$。把 [059](059-exterior.md) 的整段偶数放在同一组辅助弧上。对本原导子 $`d`$ 只需要覆盖分母为 $`d`$ 的倍数的弧。这样可以让高度随 $`d`$ 增大而下降，保留零点表，也能把分母上限推到 $`n^{1/5-\varepsilon}`$。本篇只用密度定理，不预设固定宽度的无零点区域。

## 1. 原积分的逐点分拆

令 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$，取

```math
 P=n^{1/5-\varepsilon},\quad R=n^{1/5-\varepsilon/2},\qquad
 \mathcal W=\bigcup_{q\le P}\bigcup_{a\bmod q}^*
 \{\alpha:\|\alpha-a/q\|\le R/(qn)\}.
```

这里用圆距离，$`2PR<n`$ 保证弧不相交。取 $`S(\alpha)=\sum_{p\le3n}(\log p)e(p\alpha)`$。对 $`n\le m\le2n`$ 中的偶数，仍用题面的 $`K_m`$ 和题面主弧实系数 $`M_m(v)`$。定义

```math
 \begin{aligned}
 E(m)&=\frac1m\Re\int_{\mathcal W^c}(1-K_m) S^2 e(-m\alpha)\,d\alpha,\\[3pt]
 \mathcal D_m f&=f(m)-\frac1{2L_m}\sum_{\ell=1}^{L_m}
 \big(f(m+2^\ell)+f(m-2^\ell)\big).
 \end{aligned}
```

对所有导子 $`d_i\le P`$ 的本原特征 $`\chi_i`$，按重数取零点 $`\rho_i=\beta_i+\mathrm i\gamma_i`$，要求

```math
 w_i=H(1-\beta_i)\le 4k/\varepsilon,\qquad |\gamma_i|\le h^{24}.
```

符号为 $`s_i=-1`$，另加导子 1 的极点 1，符号为 1。采用 [065](065-unit-average.md) 的 $`C_q`$，写

```math
 F(v)=\Re\sum_{i,j}s_i s_j
 \left(\sum_{q\le P}C_q(\chi_i,\chi_j;v)\right)
 \mathrm B(\rho_i,\rho_j)v^{\rho_i+\rho_j-2}.
```

得到如下纸面结论，误差对全段一致。

```math
 \begin{aligned}
 \frac{J(m)}m&=E(m)+\mathcal D_m
 \left(v\mapsto\frac{vF(v)-M_m(v)}m\right)+O_\varepsilon(h^{-6}),\\[3pt]
 \sum_{\substack{n\le m\le2n\\2\mid m}}|E(m)|^2
 &\ll n^{4/5+\varepsilon}H^6.
 \end{aligned}
 \qquad (1)
```

第一式保留了移位。由第二式，$`|E(m)|>h^{-6}`$ 的点至多 $`O_\varepsilon(n^{4/5+2\varepsilon})`$ 个。此处尚不能将这一例外数直接用于 $`J(m)`$。

## 2. 轮廓与联合计数

对 $`n/2\le v\le5n/2`$ 的偶数求宽弧上 $`S^2`$ 的第 $`v`$ 个系数并除以 $`v`$。沿用 [091 第 2 节](091-wide-spectrum.md)，以 $`\Lambda(l)W(l/n)`$ 替代原权。取 $`y=n^{-\varepsilon/100}`$，光滑函数 $`W`$ 支撑在 $`[y,3]`$，在 $`[2y,3-y]`$ 为 1，两端单调，导数满足 $`W^{(j)}\ll_j y^{-j}`$。Parseval 给出的替换误差为 $`O((\sqrt y+n^{-1/4})H^2)`$。

置 $`\alpha=a/q+u/n`$、$`V_q=R/q`$、$`I_s(u)=\int W(x)x^{s-1}e(ux)\,dx`$。特征和除以 $`n`$ 后，按 091 式 (3) 移线，取

```math
 T_d=n^{1/5-\varepsilon/4}/d,\qquad
 T_\chi\in[T_d,T_d+1],\qquad c_\chi\in[0.55,0.56].
```

每条特征共用同一轮廓。对 $`d\mid q`$，有 $`(1+V_q+y^{-1})/T_d\ll n^{-\varepsilon/4}`$。在对数变量上充分多次分部积分，原线尾部和横边任意省幂。按 091 的面积积分选取 $`c_\chi`$，左边误差至多 $`O(n^{-0.44}T_d H)`$。用 091 式 (2) 在既约分子上作正交，每项权至多 $`O(h)`$，模 $`q`$ 至多有 $`q`$ 条特征。总平方误差至多

```math
 \ll h \sum_{q\le P}qV_q\, n^{-0.48}H^2
 \ll n^{-0.08+o(1)} .
```

删非单位项及用本原特征替换诱导特征的逐项误差 $`O(H^2/n)`$ 更小。原归一化和的平方范数为 $`O(H^2)`$，故对平方系数也有幂次节省。

将 $`d\le P`$ 分为 $`O_\varepsilon(1)`$ 段 $`D n^{-\varepsilon/16}<d\le D`$，从 $`P`$ 向下排到包含 1。段内 $`U=\max_d(T_d+1)`$ 满足

```math
 D^2 U\ll D n^{1/5-\varepsilon/4+\varepsilon/16}
 \le n^{2/5-19\varepsilon/16}.
```

由 [Drappeau、Granville 和 Shao 命题 5.3](https://drappeau.perso.math.cnrs.fr/documents/smoothfuncAP-35.pdf#page=16)，对 $`0\le z\le H/2`$，所越过的全部零点中 $`w_i<z`$ 的个数为 $`O_\varepsilon(\exp((1-5\varepsilon/2)z))`$。按 $`w_i`$ 的单位区间相加，

```math
 \sum e^{-w_i}\ll_\varepsilon1,\qquad
 \sum_{w_i>4k/\varepsilon}e^{-w_i}\ll_\varepsilon h^{-10}.
```

因 $`\beta_i>0.55`$，Plancherel 给出 $`\|I_{\rho_i}\|_2^2\le\int_y^3 x^{2\beta_i-2}\,dx\ll1`$。在展开平方并求分子和后，每对的截断卷积一致有界。又由 065 式 (2)、(5)、(6) 得 $`\sum_q|C_q|\ll h`$。原来 $`n^{1/8}`$ 的导子上限在此可放宽，因为乘积估计只用 $`\log\log(v\,\mathrm{lcm}(d_i,d_j))\ll h`$。所以删去 $`w_i>4k/\varepsilon`$ 的配对只损失 $`O_\varepsilon(h^{-9})`$。

## 3. 高度与频率的截断顺序

余下实部最终都大于 $`0.9`$。对 $`\Gamma=\max(|\gamma_i|,|\gamma_j|)>n^{\varepsilon/10}`$，由 [067](067-incomplete-beta.md) 的任意子区间界及 091 式 (6)，在 $`[-V_q,V_q]`$ 上的卷积是 $`O(H\Gamma^{-1/3})`$。支撑改到 3 仅将两变量之和的范围扩到 $`[0,6]`$，缩放后的光滑权仍有一致有界的变差。这些配对总共为 $`O_\varepsilon(hH n^{-\varepsilon/30})`$。

其余项可先补齐频率。分部积分给 $`|I_\rho(u)|\ll y^{-1}(1+|\gamma|)/|u|`$，因而每对补尾至多

```math
 \ll n^{2(\varepsilon/100+\varepsilon/10)}/V_q
 \le n^{-0.28\varepsilon}.
```

此时 $`v/n\in[1/2,5/2]`$，反演后去掉两端光滑权只影响靠近 0 的输入，损失 $`O(y^{0.9})`$。反演和归一化给出 $`\mathrm B(\rho_i,\rho_j)v^{\rho_i+\rho_j-2}`$。再用 067 删除 $`\Gamma>h^{24}`$ 的配对，损失 $`O_\varepsilon(h^{-7})`$。每一个 $`T_d`$ 都覆盖剩余高度。所得实系数除以 $`v`$ 即 $`F(v)+O_\varepsilon(h^{-6})`$。

按 059 第 2 节，移位前后全圆系数换用共同素数和的代价为 $`O(\sqrt n H^2)`$，去截平项的归一化代价为 $`O(1/H)`$。减去原主弧即得 (1) 第一式。

## 4. 弧外估计还允许更大的分母

本节单独允许 $`1\le P\le n^{2/5}`$、$`P\le R\le n^{1/2}`$。用分母上限 $`\lfloor n/R\rfloor`$ 作 059 第 4 节的圆周逼近，弧外存在 $`P<q\le n/R`$ 和 $`|\alpha-a/q|\le q^{-2}`$。

在 [054 第 3、4 节](054-residue-energy.md) 取步长 1，改用 $`U=V=n^{2/5}`$。第一类的两项中，一项有 $`\log l`$ 而外系数至多 1，另一项外系数至多 $`O(H)`$ 而内权为 1。故式 (3) 给出 $`O(H^2(n/q+n^{4/5}+q))`$，其平方至多 $`O(n^2H^4/P)`$。第二类的两个长度均至少 $`n^{2/5}`$，式 (6) 括号为 $`O(1/P)`$。相加 $`O(H)`$ 个块并计入素数高次幂，得

```math
 \sup_{\mathcal W^c}|S|^2\ll n^2H^5/P,\qquad
 \sum_{2\mid m,\ n\le m\le2n}|E(m)|^2\ll nH^6/P.
```

最后一步用 $`\int |S|^2\ll nH`$、$`|1-K_m|\le2`$ 和两个长度分别作 Bessel 估计。取回第 1 节参数即得 (1)。

## 5. 核验范围

[JointDensity.lean](../lean/JointDensity.lean) 导入 [Exterior.lean](../lean/Exterior.lean)。按 [009](009-marks.md) 的环境把两文件放在同一目录，先生成 Exterior.olean 并将目录加入 LEAN_PATH。Lean 4.36.0 严格通过，仅标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.JointDensity.conductor | 联合密度指数的余量 |
| BOC.JointDensity.contour | 轮廓误差的平方和指数 |
| BOC.JointDensity.completion | 低高度补尾的指数 |
| BOC.JointDensity.normalized | 允许频率相关归一化的双长度 Bessel 界 |
| BOC.JointDensity.loss | 已有逐点单侧比较时，用平方和限制违反点数 |

以上解析推导尚未形式化。下一步检验有固定无零点带时能否取到第 4 节的端点，并直接估计原题的违反点数。
