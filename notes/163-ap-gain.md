# 163 · 任意偶数等差段中有多少项满足下界

2026-12-14 · [题面](../README.md) · [Lean](../lean/APGain.lean)

假设 Dirichlet GRH。令 $`H=\log X,\ h=\log H,\ k=\log h,\ t=\log k`$，$`\epsilon=1/1152`$。在 $`(X,2X]`$ 内任取含 $`B`$ 项的全偶等差数列，公差为正。令 $`G`$ 为其中满足题面 $`J(n)/n\ge-\epsilon`$ 的项数。下述各界对公差一致。

* 存在绝对常数 $`C>0`$，使 $`B\ge CH^2`$ 时有 $`G/B\gg k/(ht)`$。这比 [134](134-mod-pair.md) 的比例多出趋于无穷的因子 $`k/t`$。
* 记 $`C_*=\epsilon/(6e^\gamma)`$。若 $`B/H^2\to\infty`$，则 $`\liminf htG/(kB)\ge C_*`$。若进一步 $`B/(H^2 t\log t)\to\infty`$，则

```math
 \boxed{\displaystyle \liminf\ t\left(\frac{ht}{C_* k}\frac GB-1\right)\ge1.}
 \qquad (1)
```

这里 $`\gamma`$ 为欧拉常数。这些是下界。对更长的段，[137](137-short-grid.md) 的均方结果在 $`B/H^6\to\infty`$ 时已给出比例趋于 1。这里关心的是短段。

## 1. 把中心节省留到最后

采用 [004](004-truncation.md) 的奇异级数 $`\mathfrak S`$、$`W(n)=n/\varphi(n)`$，写 $`\Delta(n)=\mathfrak S(n)-M(n)/n`$，$`j_n=J(n)/n+\epsilon`$。以下分母截点 $`Q`$ 和平均 $`A`$ 均取题面实际值。我们需要

```math
 \Delta(n)\ge -O(t/k),\qquad AM/n=A\mathfrak S+O(1/h),\qquad
 j_n\le \Delta(n)+3\mathfrak S(n)+O(1). \qquad (2)
```

由 004 第 2、3 节，中心边界误差 $`E\ll(1+W)/h`$。若 $`W\le 2e^\gamma ht/k`$，得到第一式。否则 [044 式 (2)](044-prime-tail.md) 取 $`c=1/2`$，其阈值严格小于当前下界，给出 $`\Delta\ge k^2`$。把 $`\log\log n`$ 换成 $`h`$ 只改变 $`O(1/H)`$，阈值间的空隙足够。主弧积分本身的误差均可用 [001](001-multiples-of-six.md) 第 2 节取到 $`O(H^{-6})`$。

说明第二式的误差。对移位和数 $`m`$，用同一 $`Q`$ 作 004 的分解，$`w(d)=\mu^2(d)/\varphi(d)`$。有 $`E\ll(1+W(m))/h`$，尾项 $`U=\sum_{d\mid m,\ d>Q}w(d)`$。由 004 第 1 节，$`AW\ll A\mathfrak S\ll1`$。令 $`Z=\exp(H^{1/3})`$，超过 $`Z`$ 的尾项至多 $`O(h^2/H^{1/3})`$，由 $`\sum_{d\mid m}w(d)\log d\ll h^2`$ 得到。对其余除数，记 $`r_d`$ 为 2 模 $`d`$ 的奇部的阶，模 1 取 1。平均整除频率至多 $`1/r_d+1/L`$。又

```math
 \sum_d\frac{w(d)\log(2d)}{r_d}\ll1,\qquad
 \sum_{d\le Z}w(d)\log(2d)\ll(\log Z)^2.
```

第一式按 $`r_d`$ 二进分组。对 $`r_d\le R`$ 的平方自由数，全部整除 $`2\prod_{i\le R}(2^i-1)`$，其对数为 $`O(R^2)`$。同一除数对数矩估计给出分组前 $`O(\log^2(2R))`$ 的上界。第二式用 004 的 $`\sum_{d\le Z}w(d)\ll\log Z`$。除以 $`\log Q`$ 得 $`AU\ll1/h`$。这就证明第二式。

由 [011 第 3、4 节](011-square.md) 的非负筛权，$`R_w(n)/n\le4\mathfrak S(n)+o(1)`$，具体用法见 134 末段。再用 $`AR_w\ge0`$、第二式以及 [001](001-multiples-of-six.md) 的截平损失 $`O(1/H)`$，得到第三式。

## 2. 整段共用的素数

记首项为 $`a`$，公差为 $`D`$，$`g=(a,D)`$。取

```math
 Y=h/\sqrt k,\qquad
 m_0=\mathrm{lcm}\left(g,\prod_{p\le Y}p\right),\qquad U_0=W(m_0).
```

对每项 $`n`$，写 $`z_n=\sum_{p\mid n,\ p>Y,\ p\nmid D}1/(p-1)`$。每个这样的素数在数列中至多出现 $`B/p+1`$ 次。因此

```math
 \frac1B\sum z_n\ll\frac1{Y\log Y}+\frac hB,\qquad
 \mathfrak S(n)\le U_0+O(hz_n).
 \qquad (3)
```

第一式由素数计数上界分段求和及 Mertens 估计得到。第二式用 $`\mathfrak S(n)\le W(n)\le U_0 e^{z_n}`$ 及 $`W(n)\ll h`$。故 $`h\sum z_n=o(B/t)`$。这一步不用高矩。

固定 $`c<1`$。若 $`U_0>2e^\gamma h(t-c)/k`$，则整段每一项都满足

```math
 \Delta(n)\ge k^2 . \qquad (4)
```

证明时要把补入的小素数去掉。取足够大的绝对常数 $`C_1`$，使 $`\prod_{p\le Y}p\le\exp(C_1Y)`$。只增加 2 的幂，构造 $`N=2^b m_0`$，满足 $`\log N=H\exp(C_1Y)+O(1)`$。这是可行的，因为 $`m_0\le2X\exp(C_1Y)`$。此时 $`W(N)=U_0`$，$`Q_N>Q_n\exp(C_1Y)`$。又 $`h_N=h+C_1Y+o(1)`$，$`Yt=o(h)`$。对任意固定 $`c< c'<1`$ 有

```math
 \frac{h_N(t_N-c')}{k_N}=
 \frac h k(t-c'+o(1))<\frac h k(t-c).
```

故 044 式 (2) 给出 $`\Delta(N)\ge k_N^5`$。对整数 $`u`$，把它的每个素因子以概率 $`1/p`$ 独立选入乘积 $`V_u`$。由 004 的分解及 $`E\ll1`$，有绝对常数 $`c_2>0`$ 使

```math
 c_2 W(u)\Pr(V_u>Q_u)-O(1)\le\Delta(u)
 \le W(u)\Pr(V_u>Q_u)+O(1).
```

在两个乘积上同步抽取公共素因子，则 $`V_N\le e^{C_1Y}V_n`$，又 $`W(N)\ll W(n)\log Y`$。所以 $`\Delta(n)\gg k^5/\log Y`$，足以推出 (4)。

## 3. 平均所需的精度

按 $`L_n`$ 不变分成至多两段，以各段首末项作区间端点。存在支撑于这些段上的权 $`0\le b_n\le1`$，使 $`0<\eta\le1/10`$ 时

```math
 \begin{aligned}
 \sum b_n&\ge B-O(\eta B+1),\\[2pt]
 \sum b_n j_n&=\sum b_n(\Delta(n)+\epsilon)
 +O\big(H^2\log(2/\eta)+Bt/k\big).
 \end{aligned}\qquad (5)
```

这里仅需 $`\eta`$ 固定或 $`\eta=t^{-2}`$。具体取长度 $`\lambda X`$ 的区间向内各缩 $`\eta\lambda X`$，再与支撑半径 $`\eta\lambda X`$ 的非负光滑单位核卷积。只有一项的段直接给零权。

沿用 134 第 3 节式 (4) 的证明。除以 $`z=n/X`$ 后的连续权 Fourier 变换满足

```math
 |\widehat f(u)|\ll_j
 \lambda(1+\lambda|u|)^{-1}(1+\eta\lambda|u|)^{-j}.
```

这由积分范数 $`O(\lambda)`$、一次导数积分范数 $`O(1)`$ 以及 $`j+1`$ 阶导数积分范数 $`O_j((\eta\lambda)^{-j})`$ 得到。双误差按 $`|u|\asymp T`$ 求和，损失 $`H^2`$ 乘以 $`\min(\lambda T,1)(1+\eta\lambda T)^{-3}`$ 的二进和。线性项同 134，取 $`\lambda`$ 界并计入 $`O(H)`$ 层即可。超过 $`X^2`$ 的尾项用任意高阶衰减。比较奇异级数时，权的变差一致有界，134 第 4 节仍给出 $`O(H+Bh^2/H)`$ 的误差。对移位先作上述比较再平均，由 (2) 即得 (5)。

## 4. 只在坏点上舍去中心节省

若 (4) 成立，由 (5) 和 $`j_n\ll h`$ 得 $`G\gg Bk^2/h`$，远多于所需。以下设 $`U_0\le2e^\gamma h(t-c)/k`$。在 (5) 左边删去负项，再以 (2)、(3) 控制保留项。好点上的 $`b_n\Delta(n)`$ 在两边相消，坏点上的总和至少 $`-O(Bt/k)`$。于是

```math
 \epsilon\sum b_n\le
 (3U_0+O(1))G+O(H^2\log(2/\eta))+o(B/t).
```

取固定小 $`\eta`$ 和充分大的 $`C`$ 得第一项结论。若 $`B/H^2\to\infty`$，先取极限下界再令 $`\eta\downarrow0`$，得到首项常数。最后取 $`\eta=t^{-2}`$，在 (1) 的段长假设下有

```math
 \frac{ht}{C_*k}\frac GB\ge
 \frac{t}{t-c}\left(1-o(1/t)\right).
```

令 $`c`$ 从下方趋于 1 即证 (1)。这里尚不能指定达标点，逐偶数下界仍未证明。

[APGain.lean](../lean/APGain.lean) 按 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.APGain.excess、recover 检查对数余量及带权计数，transfer、moveCut 检查概率与阈值传递，second、density 检查比例代数。特征估计、截尾比较和渐近结论均为纸面。
