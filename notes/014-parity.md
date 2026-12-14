# 014 · 配方的极限和固定和数上的奇偶消去

2026-12-14 · [题面](../README.md) · [前一篇](013-layers.md) · [有限恒等式的 Lean 证明](../lean/Parity.lean)

把 [013](013-layers.md) 的两端都限成两个素数的乘积，为什么得不到同样的正余量？先给出平方筛中的精确损失，再直接研究素因子个数的奇偶性。主要结果是第 2 节的单侧消去和第 5 节的一种有符号的偶数层权。以下为纸面证明。

## 1. 一次配方

设 $`0<\alpha\le1/2`$。允许在 013 的平方中选任意实分段光滑系数 $`c`$，满足 $`\int_0^1c(t)\,dt=1`$。写

```math
f(s)=\int_0^{\min(s/\alpha,1)} c(t)\,dt,\quad
u(s)=s(1-s),\quad a=\int_0^{1/2} f'(s)^2\,ds,\quad
b=\int_0^{1/2}\frac{f(s)^2}{u(s)}\,ds.
```

这里 $`a=\alpha^{-1}\int_0^1c^2`$，$`b`$ 把二因子层的下限放宽到了零。若权要截到 1，或要求较小素因子超过 $`n^{1/10}`$，可用的这一层质量只会更小。由 $`u''=-2`$，

```math
f'^2-\frac{2f^2}u
=\left(f'-\frac{u'}u f\right)^2
+\left(\frac{u'}u f^2\right)'.
```

左端点 $`f(s)=O(s)`$，右端点 $`u'=0`$。利用 $`f=1`$ 在 $`[\alpha,1/2]`$ 上成立，得到

```math
a-2b=\int_0^\alpha\left(f'-\frac{u'}u f\right)^2 ds
+\frac1\alpha-\frac1{1-\alpha}-2\log\frac{1-\alpha}{\alpha}.
```

最后三项就是 $`\int_\alpha^{1/2}(u'/u)^2\,ds`$，在 $`\alpha<1/2`$ 时严格为正。对固定截点，这个缺口的最小值由 $`f(s)=u(s)/u(\alpha)`$ 在前段取到，对应 $`c(t)=(1-2\alpha t)/(1-\alpha)`$。特别是 $`\alpha\le1/4`$ 时

```math
a-2b\ge \frac83-2\log3>0.
```

因此 013 的补集论证若两边都只取二因子，连放宽后的余量 $`a(2b-a)`$ 也严格为负。两端各选不同的系数也无济于事，因为相应余量为 $`a_1a_2(b_1/a_1+b_2/a_2-1)`$。结论只针对这一论证。允许 $`\alpha=1/2`$ 是为了看清等号情形，013 的模数预算并不允许直接这样选。

## 2. 一个单侧消去定理

从这里起以和数 $`m`$ 自身为尺度，$`H=\log m`$，$`m`$ 不要求为偶数。令 $`\lambda(x)=(-1)^{\Omega(x)}`$ 为刘维尔函数，重数计入 $`\Omega`$。用 $`\tau`$ 表示正除数个数。取任意固定的 $`A,C>0`$ 和 $`0<\theta<1`$，则存在 $`B=B(A,C,\theta)`$，使如下结论成立。

设

```math
U(x)=\sum_{\substack{d\mid x\\d\le D}}a_d,\qquad
V(y)=\sum_{\substack{q\mid y\\q\le Q}}b_q,\qquad
|a_d|\le\tau(d)^C,\quad |b_q|\le\tau(q)^C.
```

只要

```math
D\le m\exp(-H^\theta),\qquad Q\le\sqrt m/H^B,
```

则对任意区间 $`I\subset(0,m)`$，一致有

```math
\boxed{\left|\sum_{x\in I\cap\mathbb Z}
 \lambda(x)U(x)V(m-x)\right|\ll_{A,C,\theta} mH^{-A}}.
```

这里没有 $`DQ\le m`$ 的条件。两个系数列可分别依赖 $`m`$，但不允许把它们换成任意的二元系数 $`a_{d,q}`$。如果在另一端也放入 $`\lambda(m-x)`$，以下证明中用于取平均的同余类计数就失效了。

## 3. 先证单位类的估计

固定 $`X`$ 为大整数，$`L=\log X`$。在本节中 $`0<\eta<1`$ 固定。设

```math
F(t)=\sum_{u s=t,\ u\le U_0}\gamma_u\lambda(s),
\qquad |\gamma_u|\le\tau(u)^C,\qquad
U_0\le X\exp(-L^\eta).
```

对区间 $`J\subset(0,X)`$、任意 $`A>0`$，取足够大的 $`B`$ 和 $`Q_0\le\sqrt X/L^B`$，有

```math
\sum_{\substack{l\le Q_0\\(l,X)=1}}
\left|\sum_{\substack{t\in J\\t\equiv X\bmod l}}F(t)\right|
\ll X L^{-A}.
\qquad (1)
```

隐常数也可依赖 $`C,\eta`$。区间、系数列及上限可以任意选取。下面逐步证明。

### 3.1 短的第一变量

所需的刘维尔函数估计是

```math
\sum_{l\le\sqrt T/(\log T)^{B_1}}
\max_{(b,l)=1}\left|\sum_{s\le T,\ s\equiv b\bmod l}\lambda(s)\right|
\ll_{A_1} T(\log T)^{-A_1},
\qquad (2)
```

其中 $`A_1`$ 任意固定，$`B_1`$ 足够大。说明所用定理的范围。由 $`\lambda(s)=\sum_{r^2v=s}\mu(v)`$ 以及 [Möbius 函数的 Siegel–Walfisz 估计](https://math.dartmouth.edu/~stevefan/papers/The%20Davenport-Halberstam%20Theorem%20for%20Mobius%20Function.pdf#page=3)，对固定 $`K,N`$、$`l\le(\log T)^K`$ 的单位类，内和为 $`O_{K,N}(T(\log T)^{-N})`$。对 $`r\le T^{1/4}`$ 直接应用该估计，对更大的 $`r`$ 平凡求和。大于足够高次对数幂的模数可用长度除以模数加一及 $`1/\varphi(l)\ll \log(2l)/l`$ 检查 Siegel–Walfisz 准则。

使用 [Granville–Shao 定理 1.1(b)](https://doi.org/10.1017/fms.2018.14)。$`\lambda`$ 及其狄利克雷逆 $`\mu^2`$ 的 Euler 因子分别为 $`(1+p^{-s})^{-1}`$ 和 $`1+p^{-s}`$，负对数导数的系数绝对值均由 Mangoldt 函数控制。素数上的限制为负的素数指示函数，满足[经典平均分布定理](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12)。故得到 (2) 中减去单位类均值的版本。把均值补回也足够小，因为

```math
\sum_{s\le T,\ (s,l)=1}\lambda(s)
=\sum_{r\mid l}\mu(r)\lambda(r)\sum_{v\le T/r}\lambda(v),
```

而 $`r\le\sqrt T`$，且 $`\sum_{l\le\sqrt T}\tau(l)/\varphi(l)\ll(\log T)^3`$。这就得到 (2)。

对 (1)，可先删去 $`t\le X/L^K`$，也可以删去总长度 $`O(X/L^K)`$ 的固定个数区间。实际代价至多

```math
\sum_{t\text{ 被删}}\tau(t)^{C+1}\tau(X-t)\ll X L^{-K/2+O_C(1)}.
\qquad (3)
```

这是将 $`l`$ 的求和放到内部，用 Cauchy 和固定阶除数矩。本文所用 $`\sum_{t\le X}\tau(t)^j\ll_j X L^{O_j(1)}`$ 可直接用 $`X/t`$ 放大后乘 Euler 因子。取 $`K`$ 足够大。再对 $`u\le L^M`$，若 $`(u,l)>1`$ 就无贡献，否则 $`s`$ 在模 $`l`$ 的一个单位类中。两个端点均至少是 $`X/L^{K+M}`$ 的常数倍，用 (2) 相减。对 $`u`$ 求和只损失固定对数幂。这里 $`M`$ 可稍后选定，$`B`$ 最后选取。

### 3.2 两个长变量

把 $`u>L^M`$ 和 $`s`$ 的范围分割成公比 $`1+L^{-K}`$ 的区间。在原有上下限处截断，得到 $`O(L^{2K+2})`$ 个小盒。碰到 $`us`$ 的两个区间端点的盒只涉及总长度 $`O(X/L^K)`$ 的整数区间，按 (3) 可以去掉。其余有贡献的小盒的变量尺度 $`U,S`$ 满足

```math
US\ll X,\qquad U\gg L^M,\qquad
S\gg\exp(L^\eta)/L^K.
```

固定一个小盒。用特征正交性，写 $`l=dk`$，其中 $`d`$ 为导子。将与 $`k`$ 互素的条件放入两列系数。和 [013 第 5 节](013-layers.md) 相同，对 $`D_0< d\le2D_0`$、$`D_0\ge L^R`$，由 [乘法大筛 §14.1](https://people.math.harvard.edu/~landesman/assets/analytic-number-theory-notes.pdf#page=89)，固定 $`k`$ 的贡献为

```math
\ll\frac{L^{O_C(1)}}{\varphi(k)}
\left(\frac X{D_0}+\frac X{\sqrt U}
+\frac X{\sqrt S}+D_0\sqrt X\right).
```

这里第一列平方和至多 $`U L^{O_C(1)}`$。先按 $`A,C,K`$ 选足够大的 $`M,R`$，再取 $`B`$，可吸收小盒数、二进分段及 $`\sum_{k\le Q_0}1/\varphi(k)\ll L`$。

低导子 $`d\le L^R`$ 包含主特征。对模 $`d`$ 的本原特征 $`\chi`$，第二列的和写成

```math
\sum_{r\mid k}\mu(r)\lambda(r)\chi(r)
\sum_{v:\ rv\text{ 在第二列区间内}}\lambda(v)\chi(v).
```

当 $`r\le\sqrt S`$ 时，$`\log(S/r)\gg L^\eta`$。故 $`d`$ 小于该对数的某个固定次幂。用 3.1 的小模数估计，对单位类求和，内和为 $`O_N((S/r)L^{-N})`$，$`N`$ 任意大。其余 $`r`$ 用 $`O(\sqrt S)`$，于是总和 $`\ll_N \tau(k)S L^{-N}`$。第一列平凡求和，利用 $`1/\varphi(dk)\le1/(\varphi(d)\varphi(k))`$，所有小导子与 $`k`$ 的总损失只含对数幂。(1) 得证。

最后，(1) 的每项还可乘 $`\tau(l)^C`$。用 Cauchy，将无权的 (1) 与带 $`\tau(l)^{2C}`$ 的平凡估计相乘再开方。后者和 (3) 一样，至多为

```math
\sum_{1\le t< X}\tau(t)^{C+1}\tau(X-t)^{2C+1}\ll X L^{O_C(1)}.
```

关键是剩余类一直固定为 $`X`$，并且 $`X-t>0`$。加权版仍能节省任意指定的对数幂。

## 4. 将非单位类换成单位类

展开 $`V`$，取 $`c=(m,q)`$，$`q=cl`$，$`m=cX`$。条件 $`x\equiv m\bmod q`$ 等价于 $`x=ct`$ 且 $`t\equiv X\bmod l`$，其中 $`(X,l)=1`$。刘维尔函数完全乘性给出 $`\lambda(x)=\lambda(c)\lambda(t)`$。又

```math
d\mid ct\quad\Longleftrightarrow\quad d/(d,c)\mid t.
```

于是 $`\lambda(t)U(ct)`$ 是第 3 节的 $`F(t)`$，系数为

```math
\gamma_u=\lambda(u)\sum_{\substack{d\le D\\d/(d,c)=u}}a_d,
\qquad |\gamma_u|\le\tau(c)^{C+1}\tau(u)^C.
```

因为 $`d=u g`$ 且 $`g\mid c`$。注意系数只依赖 $`c,u`$，并不随 $`l`$ 改变。

若 $`c\le\exp(H^\theta/2)`$，则 $`\log X\asymp H`$，$`D\le X\exp(-(\log X)^{\theta/2})`$ 对充分大的 $`m`$ 成立，且 $`Q/c\le\sqrt X/(\log X)^B`$。用 (1) 的加权版，提取系数中关于 $`c`$ 的因子后，对每个 $`c`$ 得到

```math
\ll \tau(c)^{2C+1}(m/c) H^{-A_2},
```

其中 $`A_2`$ 可以任取，$`B`$ 相应选定。若 $`c`$ 更大，仍有 $`X\ge\sqrt m`$，直接用第 3 节末的平凡估计，把 $`H^{-A_2}`$ 换成 $`H^{O_C(1)}`$。

最后对 $`c\mid m`$ 求和。令 $`\sigma=1/\log H`$，固定 $`j>0`$，则

```math
\sum_{c\mid m}\frac{\tau(c)^j}{c^{1-\sigma}}\ll_j H^{O_j(1)}.
```

在 $`p\le H^2`$ 处用 $`p^\sigma\le e^2`$ 及素数倒数和，在更大的素数处只需它们的个数为 $`O(H)`$。每个 Euler 因子的非常数部分为 $`O_j(p^{-1+\sigma})`$。故大 $`c`$ 的贡献还有 $`\exp(-H^\theta/(2\log H))`$ 的节省。这证明了第 2 节的定理。

## 5. 两个逐和数推论

### 5.1 奇奇和偶偶

取 [013 第 3 节](013-layers.md) 的同一个平方筛 $`V`$，沿用那里的 $`n`$ 与 $`|m-n|\le\sqrt n`$。设 $`V_\pm=(1\pm\lambda)V/2`$。则任意固定 $`A>0`$ 都有

```math
(V_+*V_+)(m)-(V_-*V_-)(m)
=((\lambda V)*V)(m)\ll_A n(\log n)^{-A}.
```

等式只用交换两端。应用第 2 节前，需处理小素数互素条件。对 013 的 $`p\le Y`$，以 $`x\bmod p\in\{0,m\}`$ 为坏事件。用 [011 第 3.1、3.2 节](011-square.md) 相邻两阶容斥之差控制截断误差的绝对值，因为 $`|\lambda|=1`$ 且两个平方都非负。独立模型中的宽度小于任意对数负幂，取整误差 $`n^{0.9996+o(1)}`$。这里保留实际的大素数密度即可，其绝对和至多为对数幂，无须把实际密度换成独立密度。

对截断后的主和，每个小素数的坏事件可以写成 $`p\mid x`$ 或 $`p\mid m-x`$，若 $`p\mid m`$ 只取前者。按两端的除数分组，各端模数上限为 $`n^{0.4998+o(1)}`$。把小素数选取个数在两端分别固定，得到两个独立系数列，只需加总 $`O((\log\log n)^2)`$ 种个数。定理遂可应用。

由于 $`V_-`$ 包含素数指示函数，偶偶项至少有原素数对那么大，容许上述误差。奇奇中仍有一端或两端为奇数个素因子的合数，不能据此给出素数对下界。

### 5.2 有符号的偶数层与素数无法被这一类权区分

令 $`P(x)=\mathbf1_{x\ {\rm prime}}\log x`$，定义

```math
L(x)=\sum_{d\mid x}\mu(d)(\log x-2\log d)_+,\qquad
E(x)=\mu^2(x)\frac{1+\lambda(x)}2 L(x).
```

这是只支撑在有偶数个素因子的平方自由合数上的权，允许负值。平方自由时将 $`d`$ 与 $`x/d`$ 配对，用 $`\mu(x/d)=\lambda(x)\mu(d)`$，得到

```math
(1-\lambda(x))L(x)=\sum_{d\mid x}\mu(d)\log(x/d^2)=2P(x).
```

最后一步只需对每个素因子的对数分别收集系数。于是对所有 $`x\ge1`$，包括非平方自由的情形，有

```math
E-P=\lambda\mu^2 L.
```

对第 2 节的 $`V`$，另取 $`U_1`$ 形如该节的 $`U`$，但除数上限为 $`D_1\le\sqrt m\exp(-H^\theta)`$。则任意指定 $`A>0`$，取 $`B`$ 足够大，有

```math
\boxed{\sum_{x\in I\cap\mathbb Z}(E(x)-P(x))U_1(x)V(m-x)
\ll mH^{-A}}.
```

为证此式，将 $`\mu^2(x)=\sum_{r^2\mid x}\mu(r)`$ 截在 $`r\le H^K`$。例外整数总数 $`O(m/H^K)`$，每项绝对值均以 $`H`$ 乘两端除数函数的固定次幂控制，所以 Cauchy 和除数矩使误差足够小。把 $`\log x`$ 按步长 $`H^{-K}`$ 划分，每段以左端值代入 $`L`$。取正部是 1-Lipschitz 的，误差至多 $`\tau(x)H^{-K}`$，再用除数矩即可。先把 $`K`$ 选得足够大。

现在把 $`r^2,d`$ 及 $`U_1`$ 内的除数按最小公倍数合并。总上限为

```math
H^{2K}\sqrt m\, D_1\le m\exp(-H^{\theta/2}).
```

每个合并系数至多是 $`H`$ 乘除数个数的固定次幂。除去 $`H`$ 后，每段应用第 2 节，取足够大的节省以覆盖 $`O(H^{K+1})`$ 段即可。

例如 $`I\subset(m^{2/3},m)`$ 时，对任意上述 $`V`$ 有

```math
\sum_{2\le d\le D_1}
\left|\sum_{x\in I\cap\mathbb Z,\ d\mid x} E(x)V(m-x)\right|
\ll mH^{-A}.
```

只须将 $`U_1`$ 中 $`d=1`$ 的系数设为零，其余选成每个内和的符号。此时 $`U_1`$ 在相关素数上恒为零。这个推论也解释了为什么只在一端查出一个小因子，另一端仍用短除数和，容易把需要的有符号相关一起消掉。

## 6. 尚待解决的地方和核验范围

上述定理保留了确切的 $`x+y=m`$。限制来自可用的检测权。若把第 5.2 节另一端也换成 $`E-P`$，就会在同一个和中出现 $`\lambda(x)\lambda(m-x)`$，单位类变换后不能把第二个符号移出。这是下一步要检验的相关。原题仍未证明。

[Parity.lean](../lean/Parity.lean) 用 Lean 4.36.0、同 009 的 Mathlib 严格通过，仅标准三公理。可在相同版本运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Parity.lean
```

| 定理 | 验证内容 |
| --- | --- |
| BOC.Parity.gap | 第 1 节开区间内的微分恒等式 |
| BOC.Parity.progression | 提取公因子后的单位类及同余双向换元 |
| BOC.Parity.pullback | 乘以公因子后整除条件的等价式 |
| BOC.Parity.diagonal | 奇奇与偶偶之差的逐点展开 |
| BOC.Parity.reflect | 有限置换配对，把带符号的全和变成取正部的和 |

积分、分布定理、除数矩、求和误差及素因子系数的识别仍属纸面推导。
