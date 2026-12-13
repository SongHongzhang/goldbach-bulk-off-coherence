# 012 · 两个合数端的指数尾界

2026-12-14 · [题面](../README.md) · [非负合数权](011-square.md) · [有限频率的 Lean 核验](../lean/Resonance.lean)

**纸面结果。** [011](011-square.md) 的合数权在两端同时按素因子个数加上指数权，仍能得到与原来同阶的逐偶数上界。由此，对任意固定误差预算，二次幂移位平均只需保留固定多层。中心所需层数则可以随奇异级数的对数增长。

## 1. 陈述

置 $`H=\log n`$，$`h=\log H`$，$`z=n^{1/h^2}`$，$`D=n^{1/4-1/h^2}`$，$`v_p=\log p/H`$。记 $`\omega(x)`$ 为不同素因子个数，$`v_*(x)=\min_{p\mid x}v_p`$。只对区间 $`(\sqrt n,n]`$ 中所有素因子都大于 $`z`$ 的平方自由合数求和，取

```math
F(x)=\left(\sum_{d\mid x,\ d\le D}
       \mu(d)\frac{\log(D/d)}{\log D}\right)^2.
```

对任意固定的

```math
1<\rho<\pi^2/8,\qquad 0<\beta<2-16\rho/\pi^2,
```

每个充分大的偶数 $`n`$ 和每个偶数 $`|m-n|\le\sqrt n`$ 都满足

```math
\boxed{\displaystyle
\sum_{x+y=m}
 F(x)F(y)\frac{\rho^{\omega(x)+\omega(y)}}{(v_*(x)v_*(y))^\beta}
 \ll_{\rho,\beta} \frac{n\mathfrak S(m)}{H^2}.}
```

例如可同时取 $`\rho=6/5`$、$`\beta=1/25`$。这个估计只需要上筛。没有假定素数对的渐近式。

[讨论 5351 的二次权估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5351#discussioncomment-20194296) 把一个差分权放在素数的反射端，用正弦乘积控制尾部。这里两端都是合数，且每端都要把一次截断的差分**先平方**。对每端的两个频率，若分别用平方均值再作 Cauchy，就会遇到一个临界的对数发散。第 3 节保留了频率之比。

## 2. 一端产生两个频率

令 $`a=\log D/H`$，最终 $`1/5\le a\le1/4`$。三角形函数 $`g_a(v)=\max(1-|v|/a,0)`$ 的 Fourier 反演为

```math
g_a(v)=\int_{\mathbb R} e^{itv}
\frac{a}{2\pi}\left(\frac{\sin(at/2)}{at/2}\right)^2 dt .
```

在零点用连续延拓。此式也可将两个长度为 $`a`$ 的区间指示函数卷积后得到。积分密度为 $`O((1+|t|)^{-2})`$。令

```math
f(t)=2|\sin(t/2)|,\qquad d\mu(t)=\frac{dt}{(1+t)^2}\quad(t\ge0).
```

由于 $`x`$ 平方自由，除数和在频率 $`t`$ 处恰给出 $`\prod_{p\mid x}(1-e^{itv_p})`$。若把一部分素因子组成乘积 $`b\mid x`$，则其余每个因子取绝对值后至多为 2。于是

```math
F(x)\ll 4^{\omega(x/b)}
\iint\prod_{p\mid b}f(tv_p)f(sv_p)\,d\mu(t)d\mu(s).
```

下一步先解决下面的双积分。对任意 $`u\ge1`$ 令 $`w=n^{1/u}`$，

```math
P_u(t,s)=\sum_{z< p\le w}\frac{f(tv_p)f(sv_p)}p .
```

我们将证明一致有

```math
\iint (1+\min(t,s)^\beta)\exp(\rho P_u(t,s))\,d\mu(t)d\mu(s)\ll_{\rho,\beta}1.
```

## 3. 汇总所有有理共振

若 $`w\le z`$，结论直接成立。其余情形下，对 $`\max(t,s)>\sqrt H`$，用 $`P_u\le 4\sum_{z< p\le n}1/p\le 8\log h+O(1)`$。因 $`\beta<1`$，这部分积分至多为 $`O_{\rho,\beta}(h^{8\rho}H^{-(1-\beta)/2})`$。

在余下范围，使用 [Mertens 公式 (6.3.3)](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 分部求和。素数倒数和的余项为 $`O(1/\log z)`$，被积函数关于 $`v`$ 的总变差为 $`O(t+s)`$，故

```math
P_u(t,s)\le \int_0^1 f(tv)f(sv)\frac{dv}{v}+O(1).
```

由对称性设 $`t\le s`$。若 $`t\le1`$，用 $`f(tv)\le tv`$ 即可。否则换元 $`r=s/t`$、$`x=tv`$。小于 1 的 $`x`$ 部分有界。对 $`1\le x\le t`$，用绝对收敛的余弦级数

```math
f(x)=\frac4\pi\left(1-\sum_{j\ge1}b_j\cos(jx)\right),
\quad b_j=\frac2{4j^2-1}
=\frac1{2j-1}-\frac1{2j+1},\quad \sum_{j\ge1} b_j=1.
```

系数由在 $`[0,2\pi]`$ 上积分得到。对于 $`c\ge1`$，$`\int_1^t\cos(cx)\,dx/x=O(1)`$，这是一次分部积分。对 $`0< c<1`$，先在 $`\min(t,1/c)`$ 处分开，可得上界 $`\log\min(t,1/c)+O(1)`$。因此展开 $`f(x)f(rx)`$ 时，单个余弦项及和频项均只花常数。差频处令

```math
L_{jk}=\log\min\{t,\max(1,|j-kr|^{-1})\},
```

恰好共振时取 $`\log t`$。用 $`2\cos(jx)\cos(krx)=\cos((j-kr)x)+\cos((j+kr)x)`$，置 $`A=8\rho/\pi^2<1`$，得到

```math
\rho P_u(t,s)\le 2A\log t+A\sum_{j,k\ge1}b_j b_k L_{jk}+O_\rho(1).
```

**保留和频、差频分解中的系数 $`1/2`$。** 这使得差频前面的 $`A`$ 严格小于 1。对权重 $`b_j b_k`$ 用 Jensen 不等式，有

```math
\exp\left(A\sum_{j,k} b_j b_k L_{jk}\right)
\le \sum_{j,k}b_j b_k\max(1,|j-kr|^{-A}).
```

对每个 $`j,k`$，右侧对应函数在 $`r\ge1`$ 上对 $`dr/r^2`$ 的积分至多为 $`1+2/(k(1-A))`$。只需在 $`|j-kr|<1`$ 时换元 $`y=j-kr`$。所以即使把所有有理中心都算上，积分仍然有界。最后 $`ds=t\,dr`$，外层积分至多为常数倍的

```math
\int_1^\infty t^{\beta+2A-3}\,dt.
```

它收敛恰好需要这里使用的 $`\beta+2A<2`$。至此证明第 2 节的双积分界。

## 4. 在两端一起提取小素因子

若两端有公共素因子，该素数大于 $`z`$ 且整除 $`m`$。与 [011 第 5 节](011-square.md) 相同，即使乘上指数权和最小因子权，贡献至多

```math
n\exp(O_\rho(h^2))h^{4\beta}\sum_{p\mid m,\ p>z}1/p=o(n/H^2).
```

以下设 $`(x,y)=1`$。给定一对 $`x,y`$，在 $`64,128,256,\ldots`$ 中取第一个 $`u`$，使得所有不超过 $`w=n^{1/u}`$、整除 $`xy`$ 的素数的乘积至多为 $`n^{1/4}`$。当 $`u\ge h^2`$ 时乘积为空，故这个选择总存在。把这些素数在两侧的乘积分别记作 $`b,c`$。于是 $`\omega(x/b),\omega(y/c)\le u`$。

若 $`u>64`$，上一步未成功。不超过 $`w^2`$ 的素因子乘积大于 $`n^{1/4}`$。从 $`(w,w^2]`$ 再依次取素因子，直至刚超过这个阈值，新增的两侧乘积记为 $`b',c'`$。若 $`u=64`$，就取 $`b'=c'=1`$。置 $`l=bb'`$、$`k=cc'`$。因最多多取一个不超过 $`n^{2/u}`$ 的因子，总有

```math
lk\le n^{1/3},\qquad u>64\ \Longrightarrow\ lk>n^{1/4}.
```

固定这样的选择。由 $`l\mid x`$、$`k\mid y`$ 及 $`(l,k)=1`$，$`x`$ 落在模 $`lk`$ 的一个剩余类。把该类写成等差数列，参数区间长度至多 $`n/(lk)+1`$。对于 $`p\le w`$ 且 $`p\nmid lk`$，两端都必须避开模 $`p`$ 的零类。因此参数要避开 $`\nu_p(m)`$ 个类，其中 $`p\mid m`$ 时为 1，其余时为 2。对 $`p\mid lk`$ 干脆不筛。

[003 第 2 节](003-energy.md) 的大筛论证给出有序对数目上界

```math
\ll\frac{n}{lk}\frac{u^2\mathfrak S(m)}{H^2}.
```

的确，取分母上限 $`\sqrt{n/(lk)}\ge n^{1/3}`$，归一化的分母对数期望至多 $`4\log w\le H/16`$，可用的分母质量至少占一半。由于 $`lk`$ 的素因子都大于 $`z`$，跳过它们的代价为 $`\exp(O(h^2/z))`$。若 $`w< z`$，筛至 $`w`$ 仍然有效。这里不要求等差数列的参数本身是素数。

## 5. 支付未提取因子的代价

在第 4 节所得上界上应用第 2 节。除 $`n\mathfrak S(m)/H^2`$ 外，未提取的因子至多花

```math
u^2(4\rho)^{2u}.
```

当 $`u>64`$ 时利用 $`lk>n^{1/4}`$，插入一个至少为 1 的因子

```math
e^{-8u}(lk)^{32u/H}.
```

当 $`u=64`$ 时也可这样做，只需补一个固定常数 $`e^{512}`$。现在放开所有乘积大小限制。来自 $`(w,w^2]`$ 的附加因子，按两端归属求和，代价至多

```math
\exp\left(2\sum_{w< p\le w^2}\frac{p^{32u/H}}p\right)\ll1,
```

因为 $`p^{32u/H}\le e^{64}`$，该段的素数倒数和有界。这里的常数很大，只用于证明尾部可截断。

对于 $`b`$，固定一端频率 $`t,s`$，各素因子的非负权为

```math
a_p=\frac{\rho\,p^{32u/H}f(tv_p)f(sv_p)}p,\qquad z< p\le w.
```

不计最小因子时，总和不超过 $`\prod_p(1+a_p)\le\exp(\rho P_u(t,s)+O_\rho(1))`$。这是因为 $`p^{32u/H}-1\ll u v_p`$，而 $`u\sum_{p\le w}v_p/p\ll1`$。对 $`c`$ 用另一对频率作相同处理。两侧独立求和只会增加上界。

最小因子满足

```math
v_*(x)^{-\beta}\le u^\beta+\sum_{p\mid b}v_p^{-\beta}.
```

标记一个素因子后，乘积上界另乘的因子至多为

```math
u^\beta+\sum_p a_p v_p^{-\beta}
\ll_{\rho,\beta} u^\beta+1+\min(t,s)^\beta.
```

为看最后一步，令 $`T=\min(t,s)`$，用 $`f(tv_p)f(sv_p)\le2\min(2,Tv_p)`$。把 $`v_p`$ 按 $`2^{-j-1}< v_p\le2^{-j}`$ 分组，每组 $`\sum 1/p\ll1`$。分别在 $`2^{-j}\le1/T`$ 和其余范围求几何级数即可，$`T=0`$ 直接成立。

由第 3 节，做完两对频率的积分后只多花 $`O_{\rho,\beta}(u^{2\beta})`$。最后留下的级数

```math
\sum_{u=64,128,\ldots}u^{2+2\beta}(4\rho)^{2u}e^{-8u}
```

收敛。第 1 节的指数尾界得证。

## 6. 可以删到哪一层

只保留 $`\omega(x)+\omega(y)\le K`$ 且两端最小素因子都至少为 $`n^\delta`$ 的配对，记为 $`C_{K,\delta}(m)`$。对 $`0<\delta<1`$ 有

```math
0\le\frac{H^2}{n}(C(m)-C_{K,\delta}(m))
\ll_{\rho,\beta} \mathfrak S(m)(\rho^{-K}+\delta^\beta).
```

由 [004](004-truncation.md)，$`A\mathfrak S`$ 有界。故对任意固定正误差，移位平均可以用固定的 $`K,\delta`$。这里只证明存在，没有给出小的数值阈值。中心做下界时，可以无损地舍去非负项。若还想控制舍弃量，则在不附加最小因子限制时，对任意固定 $`\epsilon>0`$，取

```math
K=\left\lceil\frac{(1+\epsilon)\log h}{\log\rho}\right\rceil
```

已足以使中心舍弃量在 $`H^2/n`$ 归一化后为 $`o(1)`$。若只求固定精度，可以把 $`K`$ 取为 $`\log\mathfrak S(n)/\log\rho`$ 加一个与精度有关的常数，再向上取整。

原题还缺低层配对的有向估计。下一步将比较不同筛权在半素数、三素因子以及更高层上的贡献，特别检查能否把某些交叉项交给已有的分布定理。

## 核验范围

[Resonance.lean](../lean/Resonance.lean) 核验余弦系数的有限质量、带剩余权的 Jensen 不等式、差频分解和示例参数。$`b_j`$ 在文件中以 $`j-1`$ 为索引。有限 Jensen 结论中为方便舍去了一个非负修正项，保留该项的版本见 `BOC.Resonance.slack_jensen`。级数、积分、大筛与渐近估计均为纸面证明。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Resonance.lean
```

Lean 4.36.0，Mathlib 同 009，仅标准三公理。未证明原冻结命题。
