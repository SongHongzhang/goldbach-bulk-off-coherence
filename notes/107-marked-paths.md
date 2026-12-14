# 107 · 经过中心配对的路径少一次自由选择

2026-12-14 · [题面](../README.md) · [矩阵](105-power-sieve.md) · [谱区间](106-critical-band.md) · [Lean](../lean/MarkedPaths.lean)

第 106 篇定位了一阶带符号贡献。下面在真实素数权上同时比较多阶矩，还能比较取幂后的整个向量。主弧和题面截平都可以保留。

## 1. 去掉中心的三次多项式

沿用 $`P,H,h,L,C,A,B,F,w`$，其中 $`H=\log n`$、$`h=\log H`$，$`B=C-A`$ 是全圆矩阵，$`F`$ 为题面矩阵。置

```math
 u=w/\sqrt{nH},\quad D=HA,\quad
 Z_T=H(T-T^3),\quad G_B=-D,\quad G_F=-D-HM.
```

这里 $`M`$ 是主弧上乘子 $`1-K_n`$ 的实对称矩阵，尚未截平。具体地，对实向量 $`f`$，以 $`S_f(t)=\sum_{p\in P} f(p)e(pt)`$ 记

```math
 f^{\mathsf T} M f =
 \Re\int_{\mathfrak M_n}(1-K_n(t)) S_f(t)^2 e(-nt)\,dt .
```

对 $`T=B,F`$，所有充分大偶数和 $`1\le r\le h/10`$ 的整数，有绝对常数 $`c`$ 使

```math
 \begin{aligned}
 \|(Z_T^r-G_T^r)u\|_2
 &\le H^{-1/2}(c h)^{c r},\\[3pt]
 |\langle u,(Z_T^r-G_T^r)u\rangle|
 &\le H^{-1}(c h)^{c r}.
 \end{aligned}\qquad (1)
```

当 $`r=o(h/\log h)`$ 时，右边分别是 $`H^{-1/2+o(1)}`$ 和 $`H^{-1+o(1)}`$。界只针对指定向量，不要求 $`D`$ 的算子范数有界。

## 2. 同时限制多个素数条件的 Fourier 能量

记 $`Q=Q_n`$。令 $`\mathcal U`$ 为所有分母 $`\le Q`$ 的既约圆周点周围半径 $`10/\sqrt n`$ 的弧的并。设 $`1\le k\le h`$，$`S\subset[1,n]\cap\mathbb Z`$ 上有 $`k`$ 个形式 $`\pm(x-b_i)`$ 都在 $`P`$，根 $`b_i`$ 互异、绝对值至多 $`2n`$。则对任意支撑在 $`S`$ 上的复向量 $`f`$，将 $`S_f`$ 的求和改为 $`x\in S`$，有

```math
 \int_{\mathcal U}|S_f(t)|^2\,dt
 \le (c k h/H)^k\sum_{x\in S}|f(x)|^2,\qquad
 |S|\le c n(c k h/H)^k. \qquad (2)
```

取 $`R=n^{1/6}`$、$`z=n^{1/(24k)}`$，只用 $`Q^2<\ell\le z`$ 的素数，且删去整除 $`\Delta=\prod_{i<j}(b_i-b_j)`$ 的素数。余下每个素数上恰有 $`k`$ 个不同的禁止类 $`\Omega_\ell`$，因为 $`z< n^{1/3}`$。在模 $`\ell`$ 的均匀测度上

```math
 b_\ell^*(x)=1-\frac{\ell}{k}\mathbf1_{\Omega_\ell}(x)
```

均值为零，平方均值为 $`(\ell-k)/k`$，在 $`S`$ 上恒为 1。对这些素数生成的平方自由数 $`d\le R`$，各因子之积的 Fourier 展开只用既约分母恰为 $`d`$ 的频率。由中国剩余定理、Parseval 和 Cauchy，

```math
 \sum_{a\bmod d}^{*}|S_f(t+a/d)|^2
 \ge g(d)|S_f(t)|^2,\qquad
 g(d)=\prod_{\ell\mid d}\frac{k}{\ell-k}.
```

也包括 $`d=1`$。不同既约平移 $`a/d`$ 对应的 $`\mathcal U+a/d`$ 互不相交。弧心若重合，两个平移之差的分母既整除两个小分母的最小公倍数，又只含大于 $`Q^2`$ 的素因子，只能是 1。不同弧心间距至少 $`1/(Q^2R^2)>20/\sqrt n`$。

完整乘积 $`\prod_\ell(1-k/\ell)^{-1}`$ 下，按 $`g`$ 归一化后 $`\log d`$ 的期望至多 $`k(\log z+O(1))<(\log R)/2`$。故保留的权和至少为乘积的一半。用 $`1-k/\ell\le(1-1/\ell)^k`$ 和 Mertens 乘积估计，得权和至少 $`(H/(c k h))^k`$。删去的碰撞素数中，大于 $`Q^2`$ 者的倒数和至多 $`O(k^2 H/Q^2)=o(1)`$，因为 $`\log|\Delta|\ll k^2H`$。积分再由全圆 Parseval 得 (2) 第一式。取 $`f=\mathbf1_S`$，在 $`|t|\le1/(8n)`$ 上实部至少 $`|S|/\sqrt2`$，得到第二式。

## 3. 路径经过配对位置

先取只含 $`C,D`$ 的有序乘积 $`W`$，长度 $`m`$ 满足 $`2m+1\le h`$。设 $`\epsilon(W)`$ 是含有 $`C`$ 的指示量。另取任意实对称矩阵 $`V`$，其二次型为

```math
 H\Re\int_{\mathcal U}v(t)S_f(t)^2 e(-nt)\,dt,\qquad |v|\le2 .
```

则

```math
 \|Wu\|_2+\|WV\|_{2\to2}
 \le H^{-\epsilon(W)/2}(c h)^{c(m+1)} .\qquad (3)
```

逐行 Cauchy 给 $`\|Wf\|^2\le\sum_x |f(x)|^2(W^{\mathsf T}W\mathbf1)(x)`$。从 $`x`$ 出发，右侧各条路径依次取 $`y\mapsto n-y`$ 或 $`y\mapsto n-y\pm2^j`$，各步权至多绝对常数，因为 $`H/(2L)\asymp1`$。长度 $`2m`$ 的路径给出 $`2m+1`$ 个带符号线性式。偶数步的根在 $`0`$ 附近，奇数步的根在 $`n`$ 附近，误差至多 $`2m\sqrt n`$。按形式恒等去重后，所有根互异。两个不同形式在某个整数上偶然相等也不合并。

先指定形式相等的分组，至多 $`(2m+1)^{2m+1}`$ 种。分成 $`k`$ 组时，除首项外每个新形式首次出现至多有 $`2L+1`$ 个选择，回访旧形式时两端之和决定了步长及符号。若有一条 $`C`$ 边，则两端属于不同组且恒等地相加为 $`n`$。这两组中首次出现较晚的那一组，形式已由另一组确定。即使该边本身仅仅回访旧点，也要少算一次选择。因此每种分组至多有

```math
 (2L+1)^{k-1-\epsilon(W)}
```

种路径。每条路径的起点集 $`S`$ 满足 (2)。对 $`f=u`$，有 $`|u_x|^2\le H/n`$，故 $`\sum_S|f|^2\le c H(c k h/H)^k`$。对 $`f=Vg`$，先对任意支撑在 $`S`$ 上的单位实向量 $`a`$ 估计 $`a^{\mathsf T}Vg`$。用 Cauchy 和 (2) 的 $`k`$ 及 1 两个版本，得到

```math
 \sum_S |Vg|^2\le 4H^2(c k h/H)^k(c h/H)\|g\|^2.
```

乘上路径数后正好剩 $`H^{-\epsilon(W)}`$ 及 $`(c h)^{O(m+1)}`$。这证明 (3)，也包括空乘积。

多个 $`V`$ 可以不同。将任一混合乘积从左至右按每个 $`V`$ 结束一段，最后一段作用在 $`u`$ 上。由 (3)，总长 $`m`$ 的乘积仍有同样的向量界，常数可以扩大。若其中有 $`C`$，还可在这里把乘积写成

```math
 U C V'=(U C)C(C V') .
```

因为 $`C^3=C`$，且 $`\|C\|\le1`$，取与 $`u`$ 的内积后，左右两端各省 $`H^{-1/2}`$。

## 4. 截平不妨碍取高次幂

置 $`s=\min(\tau_n,1-K_n)`$。当 $`s<\tau_n`$ 时，所有 $`1\le j\le L`$ 都有

```math
 8\|2^jt\|_{\mathbb R/\mathbb Z}^2
 \le 1-\cos(2\pi 2^jt)\le L\tau_n .
```

令 $`\delta=\sqrt{L\tau_n/8}`$，则 $`3\delta<1`$。相邻最近整数之差按倍增计算是绝对值至多 $`3\delta`$ 的整数，故后者恰为前者的两倍。于是 $`t`$ 离 0 或 $`1/2`$ 的圆周距离至多 $`\delta/2^L`$，落在 $`\mathcal U`$ 内。题面主弧也在其中。因此

```math
 X=H(T-C)=
 \begin{cases}
 G_B & T=B,\\[3pt]
 G_F-H\tau_n C+\tau_n V & T=F ,
 \end{cases}
```

其中 $`V`$ 用第 3 节的乘子 $`\mathbf1_{\mathfrak M_n}+\mathbf1_{\mathfrak m_n}(1-s/\tau_n)`$。这里把次弧截平拆为全圆常数和两个局部修正，没有对截平误差直接取幂。

展开有

```math
 Z_T=X-(C^2X+CXC+XC^2)
 -H^{-1}(CX^2+XCX+X^2C)-H^{-2}X^3 .
```

从 $`Z_T^r`$ 扣掉 $`G_T^r`$ 后，每一项要么含 $`C`$，要么系数为 $`O(1/H)`$。因为 $`-HM`$ 也属第 3 节的矩阵，每项至多含 $`3r`$ 个因子，共至多 $`c^r`$ 项。用 (3) 和双侧配对估计，再用 $`\|u\|\ll1`$，即得 (1)。

## 5. 核验范围

[MarkedPaths.lean](../lean/MarkedPaths.lean) 在 [009](009-marks.md) 的环境中严格通过，公理不超出标准三项。BOC.MarkedPaths.cubic 和 BOC.MarkedPaths.cut 核验非交换展开和切分，BOC.MarkedPaths.row 是非负行权的平方界，BOC.MarkedPaths.doubleStep 核验最近整数的倍增，BOC.MarkedPaths.mass 合并各块的有限能量不等式。

路径计数、平移筛和渐近结论是纸面推导，不使用第 105 篇的外部子群定理。多项式比较仍未确定题面一阶矩的符号。下一步检验能否分开比较正谱和负谱，先看全圆上绝对值函数的逼近。
