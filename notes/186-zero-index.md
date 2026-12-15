# 186 · 零点对角项中留下多少导子修正

2026-12-16 · [题面](../README.md) · [上一节](185-odd-window.md) · [Lean](../lean/ZeroIndex.lean)

在 [185](185-odd-window.md) 的能量中，整数上的对角项与零点上的对角项并不相等。后者含有一笔取决于 $`Q=2v`$ 的素因子的修正。以下假设 Dirichlet GRH，沿用该篇的 $`H,h,k,w,W,T,\mathcal X_v`$，且 $`v`$ 取中心和题面全部移位。估计对这些 $`v`$ 一致。

## 1. 结论与符号

记 $`I=\int_0^\infty w(x)^2\,dx`$，$`b=7/6`$ 是窗的尺度，$`\gamma_E`$ 是欧拉常数。写

```math
 c(v)=\sum_{p\mid 2v}\frac{\log p}{p-1},\qquad
 U_v=\frac2{\varphi(Q)}\sum_{\chi\in\mathcal X_v}
     \sum_{|\gamma|\le T}|W(1/2+\mathrm i\gamma)|^2,\qquad C_v=E_v-U_v .
```

零点来自诱导本原特征。每一份重数都给一个不同的指标。一个 $`r`$ 重零点在 $`U_v`$ 中出现 $`r`$ 次，尚有 $`r(r-1)`$ 个有序同高项留在 $`C_v`$ 中。我们得到

```math
 \begin{aligned}
 U_v&=I(\log(2v)-c(v))-b(\gamma_E+\log(2\pi))+o(1),\\ C_v&=I c(v)+b(\log b-1+\gamma_E+\log\pi)-R(v)/v+o(1).
 \end{aligned}\qquad (1)
```

第二式把单个和数的配对拆成一个显式基准与不同指标的交叉项。特别地，沿用 185 的主弧差 $`b_n`$ 和移位平均 $`A_n`$，

```math
 \frac{J(n)}n=A_n C_v-C_n+I\big(c(n)-A_n c(v)\big)-b_n+o(1).
 \qquad (2)
```

故还需要对每个充分大的偶数、某个固定 $`\eta>0`$ 证明

```math
 C_n-A_n C_v\le \frac1{1152}+I\big(c(n)-A_n c(v)\big)-b_n-\eta .
 \qquad (3)
```

公式中 $`I`$ 随 $`n`$ 变。虽然 $`I\to b`$，乘上无界的 $`c(v)`$ 后不能直接用 $`b`$ 代替。

## 2. 离开极点再用显式公式

[Fiorilli 与 Miller 第 3 节](https://msp.org/ant/2015/9-1/ant-v9-n1-p.pdf#page=28) 讨论了固定模数的全体特征。这里须单独算出 $`\chi(a)=-1`$ 的一半，$`a=v-1`$，并处理随 $`n`$ 改变、变换没有紧支撑的测试。取

```math
 \delta=H^{-4},\qquad \sigma=1/2+\delta,\qquad
 F_\delta(t)=W(\sigma+\mathrm i t)W(\sigma-\mathrm i t),\qquad
 g_\delta(u)=\frac1{2\pi}\int_{\mathbb R} F_\delta(t)e^{-\mathrm i tu}\,dt .
```

$`W`$ 在 0 处有极点。右移后 $`F_\delta`$ 在 $`|\Im t|\le 1/2+\delta/2`$ 解析，由 185 的核表示在带内为 $`O_\delta((1+|\Re t|)^{-2})`$。对实 $`t`$ 以及 $`1/2\le\Re s\le3/4`$、$`\Im s=t`$，有 $`|W(s)|+|W'(s)|\ll(1+|t|)^{-1}`$。这是因为核在 $`|u|\le 1`$ 上总质量至多 1，在其余部分的指数矩连同一次矩一致有界。用 185 的逐单位高度零点数和式 (5)，把截断测试换成全体零点上的 $`F_\delta`$，每个特征误差 $`O(\delta H+H^{-10})`$。

对数变量上的 Fourier 反演给出

```math
 g_\delta(u)=e^{-\sigma|u|}\int_0^\infty
        w(y)w(ye^{-|u|})y^{2\delta}\,dy .
```

所以 $`g_\delta(0)=I+O(\delta)`$ 且 $`g_\delta(u)\ll e^{-\sigma|u|}`$。令 $`f`$ 为导子，$`\epsilon`$ 为特征奇偶指标，$`\psi=\Gamma'/\Gamma`$。本原特征非主，故显式公式为

```math
 \begin{aligned}
 \sum_\gamma F_\delta(\gamma)
 &=g_\delta(0)\log(f/\pi)
 +\frac1{2\pi}\int_{\mathbb R}F_\delta(t)
       \Re\psi\left(\frac{1/2+\epsilon+\mathrm i t}2\right)dt\\ &\quad-\sum_{l\ge2}\frac{\Lambda(l)}{\sqrt l}
       \left(\chi^*(l)+\overline{\chi^*(l)}\right)g_\delta(\log l).
 \end{aligned}\qquad (4)
```

具体地，在实部 $`1+\delta/2`$ 和 $`-\delta/2`$ 之间对完备函数的对数导数取留数，测试为 $`F_\delta((s-1/2)/\mathrm i)`$。由函数方程把左线换为共轭特征的右线。两条右线的伽马项移回中线，素数项则在绝对收敛区展开并逐项平移 Fourier 积分。对每个固定 $`n`$ 先取避零高度趋向无穷，二次衰减足以压过对数导数的对数平方界。最后才令 $`n`$ 趋于无穷。

## 3. 所选特征的平均导子

设 $`\mathbb E`$ 表示在 $`\mathcal X_v`$ 上均匀平均。若 $`d\mid Q`$，模 $`Q`$ 中导子整除 $`d`$ 的特征恰由模 $`d`$ 的全部特征提升得到。由于 $`a^2\equiv1\bmod d`$，在其上用 $`1-\chi(a)`$ 的投影可得

```math
 \mathbb P(f\mid d)=
     \frac{\varphi(d)}{\varphi(Q)}\mathbf1_{d\nmid v-2}.
```

固定 $`p^r\parallel Q`$，将 $`r-\nu_p(f)`$ 写成 $`f\mid Q/p^j`$ 的指示和，$`1\le j\le r`$。暂时忽略最后的指示因子，概率之和为

```math
 \frac{\sum_{i=0}^{r-1}\varphi(p^i)}{\varphi(p^r)}
   =\frac{p^{r-1}}{p^{r-1}(p-1)}=\frac1{p-1}.
```

若指示为零，则 $`d=Q/p^j`$ 同时整除 $`2v`$ 和 $`v-2`$，故 $`d\mid4`$。每个这样的 $`d`$ 至多对应一对 $`(p,j)`$，于是

```math
 \mathbb E\log f=\log Q-c(v)+O(H/\varphi(Q)).
```

此外 $`a\not\equiv\pm1\bmod Q`$，在 $`-1`$ 处用投影即得 $`\mathbb E\chi(-1)=0`$。两种奇偶性等量出现。

## 4. 连同坏素数一起估计

由第 2 节，式 (4) 末项每个整数的权重至多为常数倍的 $`\Lambda(l)l^{-1-\delta}`$。

* 若 $`(l,Q)=1`$，则 $`\mathbb E\chi^*(l)`$ 为 $`l`$ 在模 $`Q`$ 的 1 类与 $`a`$ 类的指示之差。去掉 $`l=1`$ 后两列的第 $`j`$ 项都与 $`jQ`$ 同阶。直接用 $`\Lambda(l)\le\log l`$ 求和，得到 $`O((H/\delta+\delta^{-2})/Q)`$。
* 若 $`p^r\parallel Q`$，令 $`d=Q/p^r`$。只有 $`f\mid d`$ 时 $`\chi^*(p^j)`$ 才非零。这些特征降到模 $`d`$ 后，在 $`p^j`$ 上的取值与本原特征相同，所以

```math
 \mathbb E\chi^*(p^j)=\frac{1}{\varphi(p^r)}
 \left(\mathbf1_{p^j\equiv 1\bmod d}-\mathbf1_{p^j\equiv a\bmod d}\right).
```

第一类命中要有 $`p^j\ge d+1`$。第二类命中则 $`d\mid 2(p^j+1)`$，所以 $`3p^j\ge d`$。从 $`p^j\ge d/3`$ 开始把所有 $`p^{-j}`$ 加起来至多为 $`6/d`$。因 $`\varphi(p^r)\ge p^r/2`$，这个素数的总代价为 $`O((\log p)/Q)`$，全部坏素数合计 $`O(H/Q)`$。两项都趋于零，无须在 $`\delta=0`$ 处断言绝对收敛。

## 5. 两个常数项

由核集中于 0，$`w`$ 几乎处处趋于区间 $`(0,b)`$ 的指示函数。因此 $`I\to b`$ 且 $`F_\delta(t)\to b/(1/4+t^2)`$。在式 (4) 的伽马项中用可积界 $`O(\log(2+|t|)/(1+t^2))`$。右半平面的 Poisson 积分给出

```math
 \frac1{2\pi}\int_\mathbb R\frac{\Re\psi((1/2+\epsilon+\mathrm i t)/2)}
 {1/4+t^2}\,dt=\psi((1+\epsilon)/2).
```

也可把积分中的实部移到积分外，向下半平面闭合，只有 $`t=-\mathrm i/2`$ 这个极点，半圆上的误差为 $`O(\log R/R)`$。两种奇偶平均给 $`-\gamma_E-\log 2`$。加上 $`-I\log\pi`$ 得到 (1) 第一式。

另一方面，185 的整数对角项由素数定理分部求和给出

```math
 D_n= I\log n+\int_0^\infty w(x)^2\log x\,dx+o(1)
     = I\log n+b(\log b-1)+o(1).
```

例如以 $`\vartheta(y)=y+O(\sqrt y\log^2(2y))`$ 在 $`y\ge2`$ 分部，使用 185 的导数和大端界，误差为 $`O(n^{-1/2}H^3(1+\sqrt m))`$，补回积分小端为 $`O(1/n)`$。最后由 $`E_v=D_n-R(v)/v+o(1)`$、$`\log(v/n)=o(1)`$ 得到 (1) 的第二式，再取带符号的平均得到 (2)。

[ZeroIndex.lean](../lean/ZeroIndex.lean) 的 9 条声明严格通过，含 Mathlib 的 Dirichlet 特征投影、计数与奇偶平衡、素数幂比值、例外整除限制、重数指标拆分和方向合并。环境同 [185](185-odd-window.md)，只用标准三公理范围。显式公式、导子提升的应用、积分及渐近估计属于纸面推导。式 (3) 仍未证明。下一步检验能否用几个固定尺度把 (1) 的基准换成完整奇异级数，同时保持零点差上的乘子非负。
