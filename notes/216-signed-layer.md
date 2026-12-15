# 216 · 奇数合数的抵消发生在哪些层

2026-12-16 · [题面](../README.md) · [带权赋值](215-weighted-cut.md) · [Lean](../lean/SignedLayer.lean)

[213](213-rough-bias.md) 的 $`O_2`$ 与任意对端短权的混合主项为零。现在把它按素因子个数拆开。设 $`r`$ 计素因子个数，未减 1。沿用 [211](211-rough-gauge.md) 的 $`\theta=1/2-\rho,\ \rho=k^{-1/2},\ v\asymp k^2`$，定义

```math
 T_r=\frac Hn\sum_{\substack{x\in I,\ x\ {\rm rough}\\ \Omega(x)=r}} A_2(x),
 \qquad R=\lfloor(\log v)/100\rfloor .
```

下面证明

```math
 \boxed{
 T_3=\frac{\pi^2}3\rho+o(\rho),\quad
 \sum_{\substack{3\le r\le R\\r\ {\rm odd}}}T_r=2\rho+o(\rho),\quad
 \sum_{\substack{r>R\\r\ {\rm odd}}}T_r=-2\rho+o(\rho).}\qquad (1)
```

分界常数只为控制误差。即使允许保留任意固定多个低层，增长层上的补偿仍须检查。

## 1. 从素因子对数得到单纯形积分

对 $`r\ge2`$，写 $`s=\sum u_i,\ u_J=\sum_{j\in J}u_j`$，定义

```math
 L_\theta(u)=\sum_{J\subseteq\{1,\dots,r\}}(-1)^{|J|}(\theta s-u_J)_+,\qquad
 f_r(\theta)=\frac1{\theta r!}\int_{\substack{s=1\\u_i>0}}
 \frac{L_\theta(u)}{\prod_i u_i}\,du_1\cdots du_{r-1}.
```

按最小坐标是否入集配对，得 $`|L_\theta|\le 2^{r-1}\min_i u_i`$。将证明

```math
 \sum_{2\le r\le R}|T_r-f_r(\theta)|=o(\rho).\qquad (2)
```

令 $`G(t)`$ 为 211 的 $`G`$，上限改为 $`n^t`$，负数处置零。由 [212 第 3 节](212-rough-parity.md) 的分组筛与分部求和，一致地 $`G(t)/M=t+O(1/k)`$，$`0\le t\le\theta`$。确实在 $`t\le1/k`$ 时直接用 Mertens 乘积，较大时把该段合并为误差，其余端点用同一组筛阶。展开 $`A_2`$ 后，$`d>1`$ 的整除系数为

```math
 \mu(d)\frac{1-2/M}{G(\theta)-1}\frac d{\varphi(d)}
 \sum_{\substack{b\le D/d,\ b\ {\rm rough}\\(b,d)=1}}
 \frac{\mu^2(b)}{\varphi(b)} .
```

互素限制只改动 $`O(v^2/Z)`$，因为每个指定粗素因子支付 $`O(v/p)`$。所以在平方自由行，取 $`u_i=\log p_i/H`$，有

```math
 A_2(x)=L_\theta(u)/\theta+O(2^r/k).
```

这里补了 $`d>D`$ 的零项，常数系数为 1，且 $`s=1+O(h/H)`$。非平方自由行的总损失为 $`O(H 2^v/Z)`$。

给出 (2) 所用的一致性细节。先用 $`1/r!`$ 乘有序素数和。每个素数按倒数求和，乘回 $`H n^{s-1}`$，限定 $`n^s\in I`$。允许重复素数的损失至多 $`H v^{O(1)}/Z`$，因为有一对倒数合为平方。按 [212 第 1 节](212-rough-parity.md) 逐个变量用带经典误差的素数定理，换成 $`du_i/u_i`$，$`u_i\ge1/v`$。一次替换的测试总变差至多 $`O(H2^r)`$，其余坐标的倒数和至多 $`(\log v+O(1))^{r-1}`$。故累积误差小于任意对数负幂。对上式误差项用同样计算，以非负常数替代分子。

在截面 $`s`$ 上作 $`u_i=s z_i`$，一次齐次性抵消径向的 $`1/s`$。径向权 $`H n^{s-1}ds`$ 积分为 $`|I|/n=1+O(H^{-5})`$。在 $`\sum z_i=1`$ 上，指定最大坐标作因变量，倒数至多为 $`r`$，有 $`r`$ 种选择。所有坐标至少 $`1/(2v)`$ 时，累积系数误差至多

```math
 \ll \frac1k \sum_{r\le R}\frac{r^2 2^r}{r!}(\log(2v))^{r-1}.
```

去掉下限时，指定最小坐标 $`t\le 2/v`$，利用前面的最小坐标界。多至一个 $`r`$ 因子，其余积分给 $`\int_0^{2/v}(\log(1/t))^{r-2}dt\ll v^{-1}(\log v)^{r-2}`$，由 $`r\le R`$ 和平移后指数衰减得到。以上两处和式去掉前因子均为 $`O(v^{0.08})`$，只需插入 $`100^{R-r}`$ 再用指数级数。因 $`k\asymp\sqrt v`$，得到 (2)。

## 2. 变化率由一个端点给出

令 $`a=2\theta-1`$。对 $`1/3\le\theta\le1/2`$ 有

```math
 \boxed{\frac{d}{d\theta}(\theta f_r(\theta))=
 \frac{\Im\big((i\pi-\log(\theta/(1-\theta)))^r\big)}{\pi r!}.}\qquad (3)
```

为证此式，在正正交象限的 $`\prod du_i/u_i`$ 上积分 $`e^{-s}L_\theta`$。径向积分为 1，故得到 $`\theta r! f_r`$。正部写成线性项与绝对值之半，线性项在交错和中消失。代入
$`|x|=(2/\pi)\int_0^\infty(1-\cos(tx))\,dt/t^2`$，并利用 $`2(\theta s-u_J)=as+\sum_i(\pm u_i)`$，有

```math
 \theta f_r=-\frac1{2\pi r!}\Re\int_0^\infty (2iJ_a(t))^r\frac{dt}{t^2},\qquad
 J_a(t)=\int_0^\infty e^{-u+iat u}\frac{\sin(tu)}u\,du
 =\frac1{2i}\log\frac{1+i(1-a)t}{1-i(1+a)t}.
```

先固定各坐标做有限交错和，再换积分。绝对收敛由单个正弦因子的绝对积分 $`\ll\min(t,1+\log(1+t))`$ 保证。对数取从零连续的支。由显式式子

```math
 \partial_a J_a=i t^2\partial_t J_a,\qquad
 \partial_t J_a=\frac1{(1-iat)^2+t^2}.
```

因此求导后的被积函数在无穷处为 $`O_r(t^{-2})`$，零附近为 $`O_r(t^{r-1})`$，一致可积。对 $`\theta`$ 求导后恰为全导数的积分。代入 $`2iJ_a(\infty)=i\pi-\log(\theta/(1-\theta))`$ 得 (3)。

## 3. 奇数层的两种极限

当 $`\theta=1/2`$ 时，$`J_0(t)=\arctan t`$。奇数层为零，偶数层为

```math
 f_{2j}(1/2)=\frac{(-1)^{j+1}4^j}{\pi(2j)!}
 \int_0^{\pi/2}\frac{y^{2j}}{\sin^2 y}\,dy.
```

特别地 $`f_2(1/2)=2\log2`$，也可把 $`r=2`$ 直接放回单纯形积分。故 [215](215-weighted-cut.md) 的第二截点单端质量趋于 $`1-2\log2<0`$，首截点却趋于 1。

对奇数 $`r\ge3`$ 从 (3) 展开得到

```math
 f_r(1/2-\rho)=-2\rho\,\frac{(-1)^{(r-1)/2}\pi^{r-1}}{r!}
 +O\left(\rho^2 C^r/(r-1)!\right)
```

其中 $`C`$ 为绝对常数，来自在该区间上对 (3) 再求一次导数。首项系数从 3 起的和为 2，因为 $`\sin\pi=0`$，而一次项被拿掉了。结合 (2) 得 (1) 前两式。由 213 的单端刘维尔消去、$`t_I(A_2)=2+O_N(h^{-N})`$ 及素数定理，所有奇数合数层的总质量为 $`O_N(h^{-N})`$，相减即得末式。

所以对 $`T_r/\rho`$ 逐层取极限再求和会遗漏 $`-2`$。这说明了单端抵消的位置，不能把 (1) 的误差乘任意大的奇异级数后仍当成绝对小量。下一步在局部矩阵中直接合并两端奇偶符号，再研究真实位置上的有向比较。

[SignedLayer.lean](../lean/SignedLayer.lean) 依 [009](009-marks.md) 严格通过 8 条有限声明，限标准三公理。覆盖正部、链式系数、复端点、奇次幂、尺度和尾差的代数。积分与渐近估计为纸面推导。原命题未证。
