# 118 · 正负谱的共同主项与剩余的一阶差

2026-12-14 · [题面](../README.md) · [正负谱比较](110-arc-transport.md) · [移位筛](116-shift-basis.md) · [中心模型](117-center-model.md) · [Lean](../lean/CenterSign.lean)

写 $`[X]=\langle u,Xu\rangle`$，正负部均取非负值。沿用 $`Y=\log Q,\ S=\mathfrak S(n),\ \Delta=1+\sum_{p\mid n}(\log p)/p`$。令 $`G=G_s-K_c`$，其中 $`G_s=K_s-D`$。$`HF`$ 是第 110 篇的题面矩阵，$`[HF]=J_w/n`$。

对所有充分大偶数，令 $`B=(S/\pi)\log(Y/S)`$，有纸面估计

```math
 \begin{aligned}
 [(K_c)_\pm]&=B+O(\Delta),\qquad [G_\pm]=B+O(\Delta),\\[3pt]
 [(HF)_-]&=B+O(\Delta),\qquad [(HF)_+]=R_w(n)/n+B+O(\Delta).
 \end{aligned}\qquad (1)
```

例如 $`n=2^m`$ 时，题面的正负两部均至少以 $`(S/\pi)\log Y-O(1)`$ 增长。两部有相同的发散项。若 $`\Delta`$ 与 $`Y`$ 同阶，(1) 的误差可能盖住主项。

还可以分离有向差。对偶数族 $`\Delta\le A`$，任意 $`\max(1,A)\le t\le Y`$，定义

```math
 w_t(x)=\frac{t^2 x}{x^2+t^2},\qquad x-w_t(x)=\frac{x^3}{x^2+t^2}.
```

则一致有

```math
 \begin{aligned}
 [w_t(HF)]&=[G_s]+O_A(t^{-1/2}+t/Y)+o(1),\\[3pt]
 [HF-w_t(HF)]&=R_w(n)/n-S+O_A(t^{-1/2}+t/Y)+o(1).
 \end{aligned}\qquad (2)
```

例如取 $`t=Y^{2/3}`$，两项误差都趋于零。这里仍要估计真实中心配对和移位误差的有向和。

## 1. 首区间上的谱

取 117 的 $`M,R,T,P`$，令 $`s=S/M`$，$`v=s^{-1/2}\mathbf1_{[0,s]}`$，故 $`Rv=u`$。写 $`\alpha_k=(k+1/2)\pi`$，$`k=0,1,\ldots`$。算子 $`T`$ 在正交归一基 $`\sqrt2\cos(\alpha_k x)`$ 上的特征值为 $`(-1)^k/\alpha_k`$，直接积分可见。完备性由绕 1 奇反射到 $`[0,2]`$ 后作余弦展开得到。对 $`A_0=\pm MT`$，写 $`\mathrm{sinc}(z)=\sin(z)/z`$，有

```math
 \langle v,|A_0|v\rangle
 =2S\sum_{k\ge0}\frac{\mathrm{sinc}^2(\alpha_k s)}{\alpha_k}
 =\frac{2S}{\pi}\log(M/S)+O(S).
```

在 $`\alpha_k\le1/s`$ 处以 $`1+O((\alpha_k s)^2)`$ 代替平方，尾部用 $`(\alpha_k s)^{-2}`$ 即可。对 $`t>0`$ 令 $`f_t=A_0(A_0+it)^{-1}v`$。同一展开给出

```math
 \|f_t\|^2\ll\frac SM\sum_{k\ge0}\frac1{1+(t\alpha_k/M)^2}\ll S/t,\qquad
 |\langle v,w_t(A_0)v\rangle|\ll St/M.\qquad (3)
```

第二式中除去 $`\pm 2S`$ 后是交替和，通项的绝对值为 $`\mathrm{sinc}^2(\alpha_k s)\alpha_k/(\alpha_k^2+(M/t)^2)`$。前因子在正半轴上有界且总变差有界，后因子单峰且最大值为 $`t/(2M)`$。分部求和即得。

## 2. 移位作用在预解式向量上

对 $`t\ge\Delta`$，有

```math
 \|G_s R f_t\|\ll1,\qquad \|G_s u\|\ll1.\qquad (4)
```

第二式由 [111](111-arc-degree.md) 给出。第一式中 $`K_s`$ 由 [113](113-arc-norm.md) 的算子范数界和 $`\|f_t\|\le1`$ 处理。对 $`D`$，第 116 篇式 (2) 取 $`j=1`$ 及常系数，得

```math
 \|DR f_t\|^2\ll1+\sum_d F_3(d)|\langle U_d,f_t\rangle|^2 .
```

这里 $`U_d`$ 是区间 $`I_d`$ 的归一化指示函数。第 116 篇中变差项可忽略，因为系数绝对和至多 $`\sqrt Q`$，且 $`|u_x|\le\sqrt{H/n}`$。复向量可分实虚两部。

设 $`d\omega`$ 在每个 $`I_d`$ 上的密度等于 $`F_3(d)`$。按 Cauchy，右侧求和至多为 $`\int|f_t|^2d\omega`$。将单位区间等分成 $`\max(1,\lfloor M/\Delta\rfloor)`$ 段，每段长 $`l\asymp\Delta/M`$。对与一段相交的 $`I_d`$，由 117 第 1 节，$`\log d`$ 位于长 $`O(\Delta)`$ 的区间，故该段的 $`\omega`$ 质量为 $`O(l)`$。对每段 $`I`$ 用

```math
 \sup_I|f_t|^2\le 2 l^{-1}\int_I|f_t|^2+2 l\int_I|f_t'|^2.
```

因为 $`(Tg)'(x)=-g(1-x)`$，有 $`\|f_t'\|_2\le M/t`$。求和得 $`\int |f_t|^2 d\omega\ll1+(\Delta/t)^2`$，即得 (4)。

## 3. 绝对一阶矩

分别取 $`(X,A_0)=(K_c,MT)`$ 和 $`(G,-MT)`$。写 $`E=XR-RA_0`$，$`g_t=X(X+it)^{-1}u`$。由 117 式 (1) 及 (4)，当 $`t\ge\Delta`$ 时，

```math
 \|Ev\|+\|Ef_t\|+\|E^*u\|\ll\Delta .
```

这里对 $`E^*u`$ 中的移位项用 $`R^*G_su`$，没有假设 $`D`$ 一致有界。预解式恒等式给出

```math
 g_t-Rf_t=(X+it)^{-1}E(v-f_t),\qquad
 \|g_t-Rf_t\|\ll\Delta/t .\qquad (5)
```

又 $`\|(\mathrm{Id}-P)f_t\|\ll\Delta/t`$，因为 117 已控制 $`(\mathrm{Id}-P)A_0`$。由 $`R^*R=P+O(1/H)`$ 和 (3)，

```math
 \left|\|g_t\|^2-\|f_t\|^2\right|
 \ll\frac{\Delta\sqrt S}{t^{3/2}}+\frac{\Delta^2}{t^2}
 +\frac{\|f_t\|^2}{H}.
```

将两端在正半轴积分后乘 $`2/\pi`$，用 $`\frac2\pi\int_0^\infty x^2/(x^2+t^2)\,dt=|x|`$。在 $`0< t<\Delta`$ 上直接用两个向量的常数界。其余部分用 $`S\ll\Delta`$ 和 $`\int\|f_t\|^2 dt\ll M`$，总误差 $`O(\Delta)`$。故

```math
 [|X|]=\frac{2S}{\pi}\log(Y/S)+O(\Delta).
```

由 115 第 4 节得 $`[K_c]\ll S`$，且 $`[G_s]\ll1`$。分成两部后应用 [110 式 (1)](110-arc-transport.md) 即得 (1)。

## 4. 有向差由哪些谱值给出

设 $`\Delta\le A`$，取 $`X=G,\ A_0=-MT`$。因 $`s=S/M`$ 趋于零，首区间的平方完全位于 $`x+y\le1`$，故 $`\langle v,A_0v\rangle=-S`$。按 115 第 4 节及 $`\Pr(Z>Y)\le\Delta/Y`$，

```math
 [K_c]=S+O_A(1/Y).
```

在 (5) 中用 $`(X-it)^{-1}u=(u-\overline{g_t})/(-it)`$。内积对第二变量线性，取实部得到

```math
 [w_t(X)]-\langle v,w_t(A_0)v\rangle
 =\Re\langle u-\overline{g_t},E(v-f_t)\rangle+O(t/H).
```

具体地，$`w_t(X)=\Re(it X(X+it)^{-1})`$，其中实部按谱取。换掉 $`\langle u,Rf_t\rangle`$ 时用 $`R^*u=v+O(1/H)`$。由 (3)、(5) 和上节三个向量界，右边等于

```math
 \langle u,Ev\rangle+O_A(t^{-1/2}+t/H)
 =[G_s]+O_A(t^{-1/2}+1/Y+t/H).
```

其中 $`\langle u,Ef_t\rangle`$ 用 $`E^*u`$ 控制，最后一步用 $`\|A_0\|\ll Y`$。代回 (3) 的交替和界，即得 $`[w_t(G)]=[G_s]+O_A(t^{-1/2}+t/Y)`$。

最后把 $`G`$ 换成题面矩阵。由 110 第 3、4 节的两次 Duhamel 比较和截平误差，在 $`0\le z\le T_0=c(\log h)^\eta`$ 上，

```math
 \|(e^{izHF}-e^{izG})u\|\ll h^{-10}.
```

这里在 110 第 4 节直接取 $`HF`$，无需再作立方变换。用

```math
 w_t(x)=t^2\int_0^\infty e^{-tz}\sin(zx)\,dz
```

得到误差 $`O(th^{-10}+t e^{-tT_0})=o(1)`$，对 $`1\le t\le Y`$ 一致。再用 $`[HF]=R_w(n)/n+[G]+O(1/H)`$ 即得 (2)。

## 5. 核验范围与缺口

[CenterSign.lean](../lean/CenterSign.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.CenterSign.integrand、BOC.CenterSign.distance、BOC.CenterSign.parts 核验平方差、误差相加和正负部预算，BOC.CenterSign.cutoff 核验有向截断，BOC.CenterSign.transfer 核验 (5) 乘掉预解式后的线性映射恒等式。其余为纸面证明。涉及移位算子或题面矩阵时沿用 113 和 110 的 [Bourgain 2007 第 351 页说明 (2) 式 (1)](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3) 外部输入。仅计算中心主弧时无需该输入。

(1) 中的两个大项抵消，不能用其中一项的相对误差控制题面。即使只看 $`\Delta`$ 有界的偶数族，(2) 仍缺 $`R_w(n)/n-S+[G_s]`$ 的有向下界。对其余偶数还须保留中心除数分布。
