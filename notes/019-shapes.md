# 019 · 素因子单纯形上的差分与奇偶反相关

2026-12-14 · [题面](../README.md) · [前一篇](018-layers-bv.md) · [Lean](../lean/Shapes.lean)

把 [018](018-layers-bv.md) 两种权的逐层主项全部保留，能否强迫素数对有正质量？以下给出否定这一推理的模型。为处理任意多层及靠近零的坐标，先证明一个等距公式和一个绝对收敛估计。全文的积分恒等式是纸面证明。模型不宣称给出任何整数反例。

## 1. 形状与差分

第 $`k`$ 层由 $`v_i>0`$、$`\sum_{i=1}^k v_i=1`$ 组成。通常把 $`v_i`$ 想成对数素因子占整个对数的比例。对称函数采用不排序的测度

```math
d\nu_k=\frac{1}{k!}\frac{dv_1\cdots dv_{k-1}}{v_1\cdots v_k},
\quad \nu=\sum_{k\ge1}\nu_k,\quad
\varepsilon(v)=(-1)^k,\quad v_*=\min_i v_i .
```

第一层是质量为 1 的原子，指示函数记为 $`P`$。在整个空间上 $`\nu`$ 有无限质量。对 $`A\subseteq\{1,\ldots,k\}`$ 记 $`t_A=\sum_{i\in A}v_i`$，定义

```math
Tf(v)=\sum_A(-1)^{|A|}f(t_A).
```

互补子集给出 $`\varepsilon Tf=T\check f`$，其中 $`\check f(t)=f(1-t)`$。记 $`f_j(t)=(1-2t)_+^j`$ 和 $`w_j=Tf_j`$，则 $`w_j`$ 就是平方自由数上 [018 的权](018-layers-bv.md) 除以该数的对数。另有 $`T(1-t)=P`$。

## 2. 两个内积

对实绝对连续函数 $`f,g`$，假定一阶导数平方可积。则

```math
\boxed{\begin{aligned}
\int Tf\,Tg\,d\nu&=\int_0^1 f'(t)g'(t)\,dt,\\[3pt]
\int\varepsilon Tf\,Tg\,d\nu&=-\int_0^1 f'(t)g'(1-t)\,dt .
\end{aligned}}
\qquad (1)
```

只需证第一式。先取 $`f(t)=e^{-at}`$、$`g(t)=e^{-bt}`$，$`a,b>0`$。暂把坐标总和改成 $`u>0`$，记相应积分为 $`M(u)`$，末坐标为 $`u-\sum_{i<k}v_i`$。两次差分相乘给出 $`\prod_i(1-e^{-av_i})(1-e^{-bv_i})`$。在 $`u`$ 的紧区间内，积分级数连续且局部一致收敛，因为每个除以 $`v_i`$ 的因子至多为 $`abv_i`$，再用单纯形体积即可。

对 $`s>0`$，按非负项换序，所有坐标变成独立积分。由 $`\int_0^\infty(e^{-sv}-e^{-(s+a)v})\,dv/v=\log(1+a/s)`$ 得

```math
\begin{aligned}
\int_0^\infty e^{-su} M(u)\,du
&=\exp\left(\int_0^\infty e^{-sv}
 (1-e^{-av})(1-e^{-bv})\,\frac{dv}{v}\right)-1\\[3pt]
&=\frac{(s+a)(s+b)}{s(s+a+b)}-1
=\frac{ab}{s(s+a+b)} .
\end{aligned}
```

这是 $`ab\int_0^u e^{-(a+b)t}dt`$ 的变换。由唯一性在 $`u=1`$ 得第一式。这里唯一性也可用 $`z=e^{-u}`$ 后多项式在 $`[0,1]`$ 中稠密证明，取正整数 $`s`$ 就足够。

正整数指数的线性组合可逼近任意平方可积导数，因为 $`e^{-t}`$ 在 $`[0,1]`$ 上远离零。加常数对齐函数初值，则原函数一致逼近。由已证等距式，差分在 $`L^2(\nu)`$ 中收敛，同时在每个有限形状上逐点收敛到所需差分。所以第一式推广成立，第二式由反射得到。

## 3. 一阶绝对矩不能直接从等距式推出

对连续、分段光滑的 $`f`$，假设有限个分段且各段可光滑延拓到闭段。允许一阶导数有跳跃。对

```math
\rho>1,\qquad 0<\beta<3/2-\sqrt2\rho
```

有

```math
\boxed{\int \rho^k v_*^{-\beta}|Tf|\,d\nu<\infty .}
\qquad (2)
```

### 3.1 选一个在子集内的坐标，再选一个在外的

减去连接两端点的直线 $`l`$。其差分只在第一层有贡献。写 $`f(t)-l(t)=t(1-t)G(t)`$，端点取单侧极限。将 $`G`$ 连续且分段光滑地延拓成实轴上有紧支撑的函数。因此 $`|\widehat G(\xi)|\ll_f(1+|\xi|)^{-2}`$，变换核取 $`e^{-it\xi}`$。

在每个子集中展开 $`t_A(1-t_A)=\sum_{i\in A,j\notin A}v_i v_j`$。固定有序的 $`i,j`$，记剩余 $`r=k-2`$ 个坐标为 $`z`$，$`S=\sum z_l`$，$`a=v_i`$，则 $`v_j=1-S-a`$。两个分母恰好消掉，符号多出一个负号。记

```math
D_zG(a)=\sum_{B\subseteq\{1,\ldots,r\}}(-1)^{|B|}G(a+t_B).
```

其中 $`t_B`$ 改用剩余坐标。空列对应 $`G(a)`$。取绝对值并利用 $`k(k-1)/k!=1/r!`$，要估计的量除固定常数外至多为

```math
\sum_{r\ge0}\frac{\rho^r}{r!}
\int_{S<1}\int_0^{1-S}
\frac{|D_zG(a)|}{\min(a,1-S-a,z_*)^\beta}
\,da\prod_{l=1}^r\frac{dz_l}{z_l}.
```

令空列 $`z_*=1`$。固定 $`z`$，内积分至多为 $`C_\beta z_*^{-\beta}\|D_zG\|_2`$，因为 $`2\beta<1`$。将 $`S<1`$ 放宽为 $`z_l\in(0,1)`$。

### 3.2 按频率配权

记 $`d\Pi(z)=\sum_{r\ge0}(r!)^{-1}\prod_l dz_l/z_l`$，积分在刚放宽的立方体上。将二次范数按频率分成二进段 $`T\le|\xi|\le2T`$，$`T=1`$ 时包含原点附近，记相应部分为 $`N_T(z)`$。同 [017 的离散情形](017-absolute.md)，令

```math
w=\rho/\sqrt2,\qquad b(v)=w\max(1,(Tv)^{-1}),\qquad b_z=\prod_l b(z_l).
```

Cauchy 给出

```math
\left(\int\rho^r z_*^{-\beta}N_T(z)\,d\Pi\right)^2
\le\int\frac{\rho^{2r}z_*^{-2\beta}}{b_z}\,d\Pi
 \int b_z N_T(z)^2\,d\Pi .
```

第一个积分 $`\ll T^{\rho^2/w+2\beta}`$。先删去最小因子后，用指数级数得 $`\exp(\int_0^1\rho^2\,dv/(vb(v)))`$。再用 $`z_*^{-2\beta}\le1+\sum_l z_l^{-2\beta}`$，多出的单积分为 $`O(T^{2\beta})`$。

第二个积分中用 Plancherel，乘在 $`|\widehat G(\xi)|^2`$ 上的是

```math
\exp\left(\int_0^1 b(v)|1-e^{i\xi v}|^2\,\frac{dv}{v}\right)
\ll T^{2w}.
```

在 $`v<1/T`$ 用 $`|\xi v|`$ 界，在剩余段积分 $`2-2\cos(\xi v)`$，余弦项的积分一致有界。故第二个积分 $`\ll T^{2w-3}`$。取平方根后，二进指数为 $`\sqrt2\rho+\beta-3/2<0`$，由三角不等式得到 (2)。

## 4. 一阶矩只读端点

在 (2) 的假设下，

```math
\boxed{\int Tf\,d\nu=-f'(0+),\qquad
 \int\varepsilon Tf\,d\nu=f'(1-).}
\qquad (3)
```

先取 $`f(t)=e^{-at}`$，$`a>0`$。同第 2 节，单差分积分随坐标总和 $`u`$ 的拉普拉斯变换为 $`(s+a)/s-1=a/s`$，故在 $`u=1`$ 时积分为 $`a`$。此式对复数 $`a`$ 仍成立，因为在任意紧集内 $`|1-e^{-av_i}|\le C v_i`$，约掉分母以后级数局部一致收敛。对 $`a`$ 求两次导数并线性组合得

```math
\int T\big(t(1-t)e^{i\xi t}\big)\,d\nu=-1 .
```

在 $`G`$ 的傅里叶反演中先截到 $`|\xi|\le2^n`$。有界频率下上述局部一致的绝对界允许先积分形状。截去的部分由第 3 节的二进尾估计在 $`L^1(\nu)`$ 中趋于零。故 $`T(f-l)`$ 的积分恰为 $`-G(0)`$。加上 $`l(0)-l(1)`$ 即得第一式，反射得第二式。

## 5. 一个没有素数对的模型

两端都用上述形状，给定 $`-1\le\kappa\le1`$，取非负测度

```math
dM_\kappa(v,z)=\big(1+\kappa\,\varepsilon(v)\varepsilon(z)\big)d\nu(v)d\nu(z).
```

它表示按 $`m\mathfrak S(m)`$ 归一化后的形状质量，**不是概率分布**。若还记录 $`x/m`$ 的位置，可另外乘上 $`(0,1)`$ 内的长度测度，另一端位置取其补数。每个固定分离小格的单端系数正是该格的 $`\nu`$ 质量。在固定内部位置区间上，这也可由素数定理看出，先对前 $`k-1`$ 个素数按倒数求和，得到 $`\prod_{i<k}dv_i/v_i`$，再对最后一个素数按长度计数，给出 $`1/v_k`$。这里在排序区域上积分，已抵消 $`k!`$。区间边界在单纯形内测度为零，单素数层单独按原子计算。

由 (3)，$`\int w_j\,d\nu=2j`$，$`\int\varepsilon w_j\,d\nu=0`$。所以对任意 $`A\in L^1(\nu)`$，

```math
\int A(v)w_j(z)\,dM_\kappa=2j\int A\,d\nu,\qquad j=1,2 .
\qquad (4)
```

这些等式甚至逐行成立，即固定 $`v`$ 后对第二端积分也得到 $`2j`$。同理把 $`w_j`$ 换成 $`Tf`$，只需 $`f'(1-)=0`$ 就看不到 $`\kappa`$。按 (1)，还可把第二端换成 $`Tf\,Tg`$，只要 $`f',g'`$ 分别支撑在 $`[0,a]`$、$`[0,b]`$ 且 $`a+b\le1`$。这时其积分为 $`\int_0^1 f'g'`$。例如

```math
\int w_1^2\,d\nu=2,\qquad
\int w_1w_2\,d\nu=2,\qquad
\int w_2^2\,d\nu=8/3,
```

三者的带奇偶符号积分全为零。由 (2)，[017](017-absolute.md) 的绝对尾界在此模型中也成立，两个一阶绝对矩相乘再乘 2 即可。

令 $`E=w_1-P`$。它只在偶数层取非零值，且积分为 1。于是

```math
\int P(v)P(z)\,dM_\kappa=\int E(v)E(z)\,dM_\kappa=1+\kappa,
\qquad
\int E(v)P(z)\,dM_\kappa=1-\kappa .
```

取 $`\kappa=-1`$，每一对只含一个奇数层和一个偶数层，素数对的质量为零。即使 (4) 中第一端可以任选，仍看不出这一点。这里检验的是形状主项，没有把真实整数余因子之间的同余关系或不同和数之间的相关放进模型。

## 6. 哪种越界仍然只给出原来的未知量

取 $`1/2<a<1`$，记 $`B_a=T((a-t)_+)`$。由 (1)，$`\int\varepsilon B_a^2\,d\nu=-(2a-1)`$，这个量能读出模型参数。但在每个形状上直接有

```math
B_a=P+\varepsilon B_{1-a},\qquad
B_a^2=B_{1-a}^2+(2a-1)P .
```

第一式来自 $`(a-t)_+=a-t+(t-a)_+`$，第二式用 $`P B_{1-a}=(1-a)P`$。因此在与素数配对时，越界平方与反射平方之差只提取原本未知的素数对。要取得实质进展，须独立控制一个能读出双侧奇偶相关的量，或利用不同和数之间模型没有要求的相容性。

## 7. 核验范围

[Shapes.lean](../lean/Shapes.lean) 在 Lean 4.36.0、同 009 的 Mathlib 下严格通过，仅标准三公理。可运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Shapes.lean
```

| 定理 | 已核验范围 |
| --- | --- |
| BOC.Shapes.marks | 子集和乘补集和的有序双标记 |
| BOC.Shapes.mirror | 有限子集反射与奇偶符号 |
| BOC.Shapes.row | 零矩使每行的有限扰动消失 |
| BOC.Shapes.kernel | 二次矩变换中的有理函数约简 |

连续积分、无穷层绝对收敛和模型判断均为纸面结果。未得原题的逐偶数下界。
