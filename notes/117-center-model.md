# 117 · 中心主弧与反射积分算子

2026-12-14 · [题面](../README.md) · [中心矩](115-center-moment.md) · [单位类基](116-shift-basis.md) · [Lean](../lean/CenterModel.lean)

沿用 115、116 的记号，令

```math
 Y=\log Q,\quad S=\mathfrak S(n),\quad
 \Delta=1+\sum_{p\mid n}\frac{\log p}{p},\qquad
 (Tg)(x)=\int_0^{1-x}g(y)\,dy\quad(0\le x\le1).
```

下文构造从 $`L^2[0,1]`$ 到素数坐标空间的映射 $`R`$，并给出下列纸面比较，范数均为算子范数。

```math
 \|K_cR-RMT\|\ll\Delta,\qquad
 \|(\mathrm{Id}-P)MT\|\ll\Delta,\qquad
 \|R^*R-P\|\ll H^{-1}. \qquad (1)
```

其中 $`M=Y+O(\Delta)\asymp Y`$，$`P`$ 是区间分割上的分段常数正交投影。第一个小区间长 $`S/M`$，其归一化指示函数经 $`R`$ 正好变成 $`u`$。对 $`n=2^m`$ 或者 $`\Delta`$ 有界的偶数族，前两项误差为常数。对一般偶数，证明中还得到一个保留除数分布的矩阵，误差只需 $`O(S)`$。

## 1. 用除数权划分区间

设 $`d`$ 为与 $`n`$ 互素的平方自由数，令

```math
 f_d=\prod_{p\mid d}\frac1{p-2},\qquad m_d=S f_d .
```

以 $`w(a)/W`$ 为概率从 $`n`$ 的除数中抽取 $`a`$，其中 $`w,W`$ 如 115。记 $`Z=\log a`$，则 $`\mathbb E Z=\Delta-1`$，因为每个 $`p\mid n`$ 的入选概率是 $`1/p`$。令 $`\nu`$ 在 $`\log d`$ 处放质量 $`m_d`$，暂不限制 $`d\le Q`$。其与 $`Z`$ 的概率分布卷积后满足

```math
 \sum_d m_d\Pr(Z+\log d\le t)=t+O(1)\quad(t\ge0).\qquad (2)
```

确实，卷积在 $`\log q`$ 处的质量为 $`B\mu^2(q)\prod_{p\mid q}1/(p-\kappa_p)`$，其中 $`\kappa_p`$ 在 $`p\mid n`$ 时取 1，其他取 2，$`B=S/W`$。除去 $`B`$ 再剥离调和权 $`1/q`$，剩余的局部多项式为

```math
 (1+X/(p-\kappa_p))(1-X/p).
```

非常数系数的绝对值和为 $`O(p^{-2})`$，故乘积系数的绝对对数矩一致有界。在 1 处乘积为 $`1/B`$，与调和和公式合并即得 (2)。

由 Markov，$`\Pr(Z\le2\Delta)\ge1/2`$。所以任一区间 $`I`$ 满足 $`\nu(I)\ll |I|+\Delta`$，只需把右端延长 $`2\Delta`$ 后用 (2)。再对 $`(t-Z,t]`$ 应用此界并取期望，得到

```math
 \nu([0,t])=t+O(\Delta),\qquad S\ll\Delta.
```

将 $`m_d`$ 改为 $`m_d F_3(d)`$ 或 $`m_d b(d)`$ 时，区间上界仍成立，这里 $`F_3`$ 来自 116，$`b(d)=\prod_{p\mid d}(1+p^{-1/4})`$。展开额外乘积，指定因子 $`g\mid d`$ 后，余下变量只需平移区间，所付总系数至多 $`\prod_{p>2}(1+C p^{-1/4}/(p-2))<\infty`$。三种权另有上界 $`O(S(1+|I|))`$。只需处理长为 1 的区间，对其中的 $`d`$ 用 $`f_d b(d)`$ 或 $`f_d F_3(d)`$ 至多为 $`d^{-1}\prod_{p\mid d}(1+C p^{-1/4})`$，再按相同办法展开。

从此限制 $`d\le Q`$。置 $`M=\sum_d m_d`$，由 (2) 及 $`Z\ge0`$，$`M\ge Y-O(1)`$。又 $`\Delta\ll Y`$，对 $`p\le H`$ 用切比雪夫估计和分部求和，更大的用 $`\sum_{p\mid n}\log p\le H`$。按 $`d`$ 递增把 $`[0,1]`$ 划分为长 $`m_d/M`$ 的区间 $`I_d`$，于是

```math
 |Mx-\log d|\ll\Delta\quad(x\in I_d).
```

令 $`U`$ 把标准坐标向量映到这些区间的归一化指示函数，$`P=UU^*`$。令 $`J`$ 的第 $`d`$ 列为 $`u_x e_d(x)`$，$`e_d`$ 见 116，定义 $`R=JU^*`$。由 [111 第 2 节](111-arc-degree.md) 的小模数估计及单位类正交性，

```math
 J^*J=\left(\int_{n^{-2/3}}^1\frac{\log(nt)}H\,dt\right)\mathrm{Id}
 +O(H^{-2}).
```

这里取逐项误差 $`O(H^{-6})`$ 即足够。积分为 $`1+O(1/H)`$，这给出 (1) 的最后一式。

## 2. 从单位类回到素数

定义实对称矩阵

```math
 B_{ed}^*=\sqrt{m_e m_d}\,\Pr(aed\le Q).
```

这节和下一节证明

```math
 \|K_cJ-JB^*\|\ll S. \qquad (3)
```

先固定输入列 $`d`$。如 111 逐弧使用 Siegel–Walfisz，换掉求和的素数权。对每个分母 $`q`$，算术部分是单位类平均 $`\mathbb E_y c_q(x+y-n)e_d(y)`$。所需模数至多 $`qd\le Q^2`$，$`|e_d|\le\sqrt Q`$。若 $`q`$ 含素数平方则在最高幂的提升上平均为零。对平方自由分母，输出是各个 $`e_e(x)`$ 的线性组合。

具体地，对 $`p\nmid n`$，令 $`z=1/\sqrt{p-2}`$，$`c=1-1/(p-1)^2`$。局部算子 $`f\mapsto\mathbb E_y\, p\mathbf1_{x+y=n\bmod p} f(y)`$ 在 $`1,e_p`$ 上的矩阵为

```math
 c\begin{pmatrix}1&z\\ z&z^2\end{pmatrix}.
```

因为合格的两个单位类都避开 $`n`$，$`e_p`$ 在其上恒为 $`z`$，且这个二维空间在该算子下不变。取 $`c_p`$ 作核时还要减去左上角的 1，不取 $`p`$ 时则只保留常数投影。因此 $`\ell=[d,e]`$ 必须整除 $`q`$。对 $`p\mid n`$，两端只用常数基，选取 $`p`$ 时局部系数为 $`1/(p-1)`$。

把 $`q`$ 唯一写成 $`a\ell b`$，其中 $`a\mid n`$，$`(b,n\ell)=1`$。令

```math
 \gamma_\ell(b)=\frac{\mu(b)\mathbf1_{(b,n\ell)=1}}{\varphi(b)^2}
 \prod_{p\nmid n\ell}\left(1-\frac1{(p-1)^2}\right)^{-1}.
```

它的和为 1，且 $`\sum_b\sqrt b\,|\gamma_\ell(b)|\ll1`$。从而对任意固定 $`D>0`$，

```math
 \begin{aligned}
 \sqrt{n/H}\,(K_cJ)_{xd}
 &=\sum_e e_e(x) B_{ed}(x/n)+O_D(H^{-D}),\\[3pt]
 B_{ed}(t)
 &=\sqrt{m_e m_d}\,\mathbb E_a
 \sum_{a\ell b\le Q}\gamma_\ell(b)\Phi_{Q/(a\ell b)}(1-t).
 \end{aligned}
```

这里 $`\Phi`$ 如 111，常数因子来自 $`S=WB`$，$`B`$ 如 115。由第 115 篇的 Fourier 平方尾界，$`\|\Phi_v-1\|_{L^2[0,1]}\ll v^{-1/2}`$。因此把内和换为 $`\mathbf1_{a\ell\le Q}`$，$`L^2`$ 误差为 $`O(\mathbf1_{a\ell\le Q}\sqrt{a\ell/Q})`$，其中包括被截掉的 $`b`$ 尾。

对任意单位输入向量，在输出平方和中先用 $`H/\log x\le3`$，换成对数加权的素数测度。再按 111 逐项分部求和，利用 $`e_e`$ 的正交性，得到 (3) 左边至多为下列非负矩阵的算子范数乘以绝对常数，再加 $`O(H^{-1})`$，

```math
 \begin{aligned}
 &\left(\|B_{ed}(t)-(\log(nt)/H)B^*_{ed}\|_{L^2[n^{-2/3},1]}\right)_{e,d}.
 \end{aligned}
```

确实，先对每个输出指标在 $`L^2`$ 中用三角不等式，再对输出指标取平方和即可。这里各系数及变差至多是 $`H`$ 的固定次幂，故小模数估计可以支付展开的项数。将 $`\log(nt)/H`$ 换成 1 的矩阵误差至多 $`O(M/H)`$，用 $`\|\log t\|_2<\infty`$ 及 $`B^*_{ed}\le\sqrt{m_e m_d}`$。

## 3. 公因子造成的截断差

剩下只需对每个固定的 $`a`$ 估计以下非负矩阵，写 $`X=Q/a`$，

```math
 \sqrt{m_e m_d}
 \left(\mathbf1_{\ell\le X}\sqrt{\ell/X}
 +\mathbf1_{\ell\le X< ed}\right).
```

两项合计至多为常数倍的
$`\sqrt{m_e m_d}(\mathbf1_{ed\le X}\sqrt{ed/X}+\mathbf1_{\ell\le X< ed})`$。用权 $`\sqrt{m_d}\,b(d)`$ 作 Schur 检验。固定 $`d`$ 对 $`e`$ 求和，第一项除去 $`\sqrt{m_d}`$ 后至多 $`O(S)`$，由第 1 节长为 1 的区间估计及几何级数得到。

第二项按 $`g=(d,e)`$ 分组，写 $`e=ge'`$，则 $`X/(dg)< e'\le X/d`$。去掉互素限制后，上界为

```math
 CS\sum_{g\mid d} f_g b(g)(1+\log g)\ll S b(d).
```

最后一步用 $`1+\log g\ll g^{1/4}`$，再用充分大素数上的 $`p^{1/4}(1+p^{-1/4})/(p-2)\le p^{-1/4}`$。矩阵对称，故 Schur 检验给出 (3)。

## 4. 改为积分算子

令 $`B^0_{ed}=\sqrt{m_e m_d}\mathbf1_{ed\le Q}`$。用权 $`\sqrt{m_d}`$，对每个 $`a`$，差项的行和只需要 $`\nu`$ 在长 $`\log a`$ 的区间上的质量。由第 1 节并对 $`a`$ 取平均，

```math
 \|B^*-B^0\|\ll\mathbb E(Z+\Delta)\ll\Delta .
```

算子 $`UB^0 U^*`$ 在每个 $`I_d\times I_e`$ 上的核为 $`M\mathbf1_{ed\le Q}`$。与 $`MT`$ 的核只可能在 $`|x+y-1|\ll\Delta/M`$ 的条带内不同，故由行列积分界 $`\|UB^0 U^*-MT\|\ll\Delta`$。左乘 $`\mathrm{Id}-P`$ 得 (1) 第二式。左乘 $`R`$，再用 (3) 和 $`S\ll\Delta`$ 即得第一式。

## 5. 核验范围

[CenterModel.lean](../lean/CenterModel.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.CenterModel.mass 核验截取一半质量，BOC.CenterModel.strip 核验截断间距的一个方向，BOC.CenterModel.localSchur 和 BOC.CenterModel.kernel 核验带权 Schur 检验的二次型界。主弧、卷积和算子比较仍为纸面证明。

下一步计算 $`T`$ 在首区间向量上的绝对一阶矩，再用预解式检验加回 $`G_s`$ 后的误差。此处尚未判定题面的一阶有向差。
