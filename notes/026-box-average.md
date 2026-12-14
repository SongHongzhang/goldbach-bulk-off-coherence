# 026 · 平均乘积截点后的阶乘尾界

2026-12-14 · [题面](../README.md) · [前一篇](025-two-marks.md) · [Lean](../lean/BoxAverage.lean)

[025](025-two-marks.md) 允许在一整个开区间内改变乘积截点，主项不变。把截点选成若干均匀变量的和，可以给每个不同素因子单独分配一个变量。对每一对已标记的素数，先在剩余除数上保留符号，再取绝对值。这样得到的尾界允许给素因子个数乘上一个阶乘的幂。

## 1. 权与结论

设 $`m`$ 是充分大的偶数，$`H=\log m`$，$`h=\log H`$，$`v_p=(\log p)/H`$。固定 $`\alpha,\beta>0`$ 和

```math
37/38+\alpha+\beta<\kappa_0<\kappa_1<1 .
```

例如可取 $`\alpha=\beta=0.01`$ 和 $`[\kappa_0,\kappa_1]=[0.995,0.999]`$。令 $`J=\lceil 3H\rceil`$，用独立的均匀随机变量定义

```math
\kappa=\kappa_0+\sum_{j=1}^J U_j,\qquad
U_j\sim{\rm Unif}[0,w_j],\qquad w_j=\frac{c}{j\log^2(2j)}.
```

正数 $`c`$ 固定，取到使宽度的无穷和小于 $`\kappa_1-\kappa_0`$。以下期望只是有限重积分。

对正整数 $`x+y=m`$、$`(x,y)=1`$，取所有满足 $`p\mid x,\ q\mid y,\ p>m^\alpha,\ q>m^\beta`$ 及 $`u=x/p>1,\ v=y/q>1`$ 的素数标记。定义

```math
K_{p,q}(x,y)=v_pv_q\,\mathbb E
 \sum_{\substack{d\mid uv\\ pqd\le m^\kappa}}\mu(uv/d),
\qquad
B(x,y)=\sum_{p,q}K_{p,q}(x,y),\quad
B^*(x,y)=\sum_{p,q}|K_{p,q}(x,y)|.
```

由 [025 式 (1)](025-two-marks.md)，一致于任意区间 $`I\subset(0,m)`$，对所有固定 $`A>0`$ 有

```math
H^2\sum_{\substack{x+y=m,\ x\in I\\ (x,y)=1}}B(x,y)
=R_I(m)-|I|\mathfrak S(m)+O_A(mH^{-A}).
\qquad (1)
```

该文的估计在上述闭区间内一致。第 3 节可统一按 $`\kappa_0`$ 选取取整估计和分区参数，涉及 $`1-\kappa`$ 的节省按 $`\kappa_1`$ 选取。这里保持 $`R_I`$ 中原有的对数权。

令 $`n=\omega(xy)`$ 只计不同素因子，$`v_*= \min_{p\mid xy} v_p`$。本篇的纸面结论是，对任意固定

```math
a,b,g\ge0,\qquad a+b<1/2,\qquad b+g<1,\qquad L\ge1,
```

有

```math
\boxed{
H^2\sum_{\substack{x+y=m\\ (x,y)=1}}
 B^*(x,y)\,L^n(n!)^a\,v_*^{-g}
 \prod_{\ell\mid xy,\ \ell\ {\rm prime}} v_\ell^{-b}
\ll m\mathfrak S(m).
}
\qquad (2)
```

隐常数可依赖所有固定参数。**取绝对值的位置很重要。** 式 (2) 中已经对截点平均，且先做完一个标记内的除数和。这里没有对单个尖锐截点给出同样的绝对界。

## 2. 每个素因子用一次区间差

设 $`N=uv`$。用 $`r=N/d`$ 换元，内和为

```math
\sum_{r\mid N}\mu(r)
\mathbf1_{\kappa\ge(\log(xy)-\log r)/H}.
```

令 $`f(t)=\mathbf1_{t\ge0}`$，$`T_z f(t)=f(t+z)`$，则上式为

```math
\left(\prod_{\ell\mid N,\ \ell\ {\rm prime}}(1-T_{v_\ell})\right)
 f\left(\kappa-\frac{\log(xy)}H\right).
```

因为 $`\mu(r)`$ 自动去掉含平方因子的 $`r`$，这里不需要 $`N`$ 平方自由。若 $`|F|\le M`$ 且局部可积，则对 $`w>0,z\ge0`$，

```math
\left|\frac1w\int_t^{t+w}(F(s)-F(s+z))\,ds\right|
\le 2M z/w .
```

两个积分之差等于在 $`[t,t+z]`$ 与 $`[t+w,t+w+z]`$ 上的积分之差。所有平移与区间平均两两交换。给 $`N`$ 的每个不同素因子配一个区间平均，逐次应用上界。变量足够，因为 $`n\le 2H/\log2<3H`$。对任何 $`s>1`$，有 $`2/w_j\le C_s j^s`$。于是

```math
|K_{p,q}(x,y)|\le
 C_s^n(n!)^s v_pv_q\prod_{\ell\mid N,\ \ell\ {\rm prime}}v_\ell
\le C_s^n(n!)^s\prod_{\ell\mid xy,\ \ell\ {\rm prime}}v_\ell .
```

最后用 $`v_p,v_q\le1`$，即使标记素数仍整除 $`N`$ 也成立。每个坐标上至多有 $`1/\alpha`$ 或 $`1/\beta`$ 个标记。故只需对每个 $`n`$ 控制

```math
S_n=\sum_{\substack{x+y=m,\ (x,y)=1\\ \omega(xy)=n}}
 v_*^{-g}\prod_{\ell\mid xy,\ \ell\ {\rm prime}}v_\ell^{1-b}.
```

## 3. 按个数挑出最小的一批素数

先记录在本题上筛的代价。固定 $`0<\theta<1/2`$，取足够小的固定 $`\lambda>0`$，使 $`4\lambda<(1-2\theta)/4`$。设 $`D\le m^{2\theta}`$ 是平方自由数，指定每个素因子整除哪一端。令 $`2\le Z\le m^\lambda`$，要求所有不超过 $`Z`$ 且不整除 $`D`$ 的素数都不整除 $`xy`$。这样的数对个数至多为

```math
\ll \frac{m\mathfrak S(m)}{D(\log Z)^2}\,3^{\omega(D)} .
\qquad (3)
```

事实上，指定的整除条件给出模 $`D`$ 的一个类。若还要求两端互素，遇到 $`(D,m)>1`$ 即为空。在这个类上对等差参数使用 [003 第 2 节的大筛](003-energy.md)，分母上限 $`\sqrt{m/D}`$。每个可筛素数的禁类数 $`\nu_p`$ 在 $`p\mid m`$ 时为 1，其余为 2。完整分母权下 $`\log d`$ 的期望至多 $`4\log Z`$，因此可用分母至少保留一半质量。去除每个 $`p\mid D`$ 的筛选损失至多 $`(1-\nu_p/p)^{-1}\le3`$，这里用到 $`m`$ 为偶数。余下由

```math
\prod_{p\le Z}(1-\nu_p/p)\ll
 \frac{\mathfrak S(m)}{(\log Z)^2}
```

给出 (3)，因为除去 $`(1-1/p)^2`$ 后就是奇异级数的局部因子，遗漏的负向修正由收敛乘积控制。

将不同素因子按 $`p_1<\cdots<p_n`$ 排列，简记 $`t_i=v_{p_i}`$。对大 $`n`$，取

```math
r=\lfloor\theta n\rfloor,\qquad D=\prod_{i\le r}p_i,\qquad
Z=\min(p_r,m^\lambda).
```

最小的 $`r`$ 个对数的平均不超过全体平均，故 $`\sum_{i\le r}t_i\le 2r/n`$，满足 (3) 的条件。其余素因子都大于 $`Z`$。筛的损失满足

```math
(H/\log Z)^2\le \lambda^{-2}t_r^{-2}.
```

## 4. 阶乘来自哪里

参数按下列次序选定。先选 $`a+b<\theta<1/2`$，再选 $`s>1,\ \eta>0`$，满足

```math
s-1+a+b+\eta<\theta,\qquad g+\eta<1-b .
```

取固定整数 $`R`$ 使 $`2/R<\eta/2`$。当 $`r\ge R`$ 时，

```math
t_r^{-2}\le\prod_{i\le R}t_i^{-2/R}.
```

对第一项只拆出 $`t_1^{1-b-\eta-g}`$，其他项各拆出 $`t_i^{1-b-\eta}`$。由 $`t_1\le1`$，**丢掉这个单独拆出的非负幂**，只对另外 $`n-1`$ 个数作算术几何平均。得到

```math
t_r^{-2}t_1^{-g}\prod_{i=1}^n t_i^{1-b}
\le \left(\frac{2}{n-1}\right)^{(1-b-\eta)(n-1)}
 \prod_{i\le r} t_i^{\eta/2}.
\qquad (4)
```

未提取的 $`t_i^\eta`$ 均至多为 1。对固定的前 $`r`$ 个素数，(4) 消除了对其余素数的依赖。将 (3) 用于这批素数，计入 $`2^r`$ 种左右归属后，剩余求和至多为

```math
\sum_{p_1<\cdots< p_r\le m}\prod_{i\le r}\frac{6t_i^{\eta/2}}{p_i}
\le\frac1{r!}\left(6\sum_{p\le m}\frac{v_p^{\eta/2}}p\right)^r
\le\frac{C_\eta^r}{r!}.
```

这里按 $`2^{-j-1}<v_p\le2^{-j}`$ 分组，用 $`\sum_{p\le X}(\log p)/p\le2\log X`$ 即可。联立这些估计，由 $`r=\lfloor\theta n\rfloor`$ 和阶乘估计有

```math
S_n\ll\frac{m\mathfrak S(m)}{H^2}
 \frac{C^n}{(n!)^{1-b-\eta+\theta}}.
\qquad (5)
```

例如 $`\log(r!)=\theta n\log n+O_\theta(n)`$，所以取整不影响指数。

还要处理 $`r<R`$ 的有限多个 $`n`$。固定这样的 $`n\ge1`$，取 $`0<\lambda'\le\lambda`$ 且 $`n\lambda'<2\theta`$，令 $`Z=m^{\lambda'}`$，把所有不超过 $`Z`$ 的不同素因子放进 $`D`$。此时 $`(H/\log Z)^2`$ 有界。若没有这样的因子，$`v_*^{-g}`$ 有界。否则每个提取因子的权至多按 $`v_p^{1-b-g}`$ 计算，其素数倒数加权和有界。用 (3) 分别求和，扩大常数即可得到 (5)。

最后将 (5) 乘上第 2 节的代价以及 $`L^n(n!)^a`$。剩余阶乘指数为 $`s+a-(1-b-\eta)-\theta<0`$，求和收敛。这证明 (2)。

## 5. 逐个偶数可以保留哪些项

设 $`P=\prod_{\ell\mid xy,\ \ell\ {\rm prime}} v_\ell`$。在 (1) 中同时保留以下条件，仍然只损失 $`o(m)`$。

```math
\boxed{
 xy\ \text{平方自由},\qquad
 v_*\ge h^{-2},\qquad
 P\ge h^{-3},\qquad
 n\le \frac{3\log h}{\log\log h}.
}
\qquad (6)
```

实际上 $`\mathfrak S(m)\ll h`$。先在 (2) 分别单用 $`g=3/4`$、$`b=2/5`$、$`a=2/5`$，其余指数取零，$`L=1`$。违反后三项的代价依次至多

```math
O(mh^{-1/2}),\qquad O(mh^{-1/5}),\qquad
m h^{-1/5+o(1)} .
```

最后一项用 $`\log(n!)\ge(3-o(1))\log h`$。若已满足这些限制，且某个素数的平方整除 $`xy`$，该素数必不小于 $`Y=m^{1/h^2}`$，且它的平方整除其中一端。这样的整数对至多 $`O(m/Y)`$ 个。直接用 $`B^*\ll_{\alpha,\beta} 2^n`$，乘回 $`H^2`$ 后仍然是 $`o(m)`$。

各项估计都针对绝对值，故可同时用于原题中心及二次幂移位。若再按 [025 第 1 节](025-two-marks.md) 要求 $`x,y\ge m^{1-\delta}`$，$`0<\delta<1-\kappa_1`$，那么 $`n=4`$ 的非零项必为每端两个素数的乘积。每个标记的平均核非负。这些限制仍允许 $`n\ge5`$ 的带符号项。原题还需要中心与移位平均的单侧比较。

## 6. 核验范围

[BoxAverage.lean](../lean/BoxAverage.lean) 在 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 中严格通过，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/BoxAverage.lean
```

| 定理 | 已核验内容 |
| --- | --- |
| BOC.BoxAverage.box | 区间平均的一次平移差，以两个端点区间为界 |
| BOC.BoxAverage.cost | 宽度为常数乘负幂时的阶乘乘积公式 |
| BOC.BoxAverage.prefixCost | 由一批较小因子支付最大值的负幂所用的乘积不等式 |
| BOC.BoxAverage.margin | 最后阶乘指数的符号 |

反复区间平均、筛法、按素因子个数求和和 (1)–(6) 的渐近结论是纸面推导。下一步把这些界用于固定素因子层的积分，检查哪些层仍能维持 [019](019-shapes.md) 的完全反相关模型。
