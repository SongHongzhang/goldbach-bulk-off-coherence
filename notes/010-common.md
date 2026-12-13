# 010 · 同一个合数权与中心截断误差的最优常数

2026-12-14 · [题面](../README.md) · [截尾](004-truncation.md) · [除数分布](008-divisors.md) · [区间标记](009-marks.md)

**纸面结果。** 固定充分大的偶数 $`n`$，取

```math
H=\log n,\qquad h=\log H,\qquad b=\frac{\log h}{\log\log h},
\qquad W=\prod_{p\le H/16}p .
```

用 $`S_W(m)`$ 表示只乘到 $`H/16`$ 的 Goldbach 奇异级数。用 $`M`$ 和 $`A`$ 表示 [001](001-multiples-of-six.md) 中固定弧集上的主弧系数和二次幂移位平均。则

```math
\boxed{\displaystyle\limsup_{\substack{n\to\infty\\2\mid n}}
 b\left(\frac{M(n)}n-S_W(n)\right)=2e^\gamma\log 17},
\qquad \frac{AM}{n}=A S_W+o(1).
```

特别地，中心有 $`M(n)/n\le S_W(n)+o(1)`$。这里必须允许一点正误差，即使不计任何素数分布定理的余项也是如此。第 5 节用这两种比较把中心和所有移位的两端都换成同一个整数权。仍缺有符号卷积的逐偶数下界。

## 1. 截断素数的代价

对偶数 $`m`$，若 $`p\mid m`$ 令 $`s_p(m)=p/(p-1)`$，否则令 $`s_p(m)=1-1/(p-1)^2`$。写

```math
S_W(m)=\prod_{p\mid W}s_p(m),\qquad
\mathfrak S(m)=\prod_p s_p(m).
```

在 $`|m-n|\le\sqrt n`$ 内一致有

```math
-O(1/H)\le \log\frac{\mathfrak S(m)}{S_W(m)}
 =\sum_{p\mid m,\ p>H/16}\frac1p+O(1/H)
 \le\frac{\log17+o(1)}{h}.
```

负项和二次余项由 $`\sum_{j>H/16}j^{-2}`$ 控制。为看清右端常数，把入选素数从小到大换成 $`H/16`$ 之后同样多个最小的素数。倒数和只增，所需的对数和只减，预算为 $`\log m=H+o(1)`$。由[素数定理](https://zteitler.github.io/analytic-number-theory-notes/sec-bertrand-pnt.html)，任取固定 $`\epsilon>0`$，新素数全不超过 $`(17/16+\epsilon)H`$。对固定 $`0< c< d`$，分部求和给出

```math
\sum_{cH< p\le dH}\frac1p=\frac{\log(d/c)+o(1)}{h}.
```

令 $`\epsilon`$ 趋零即可。由 [004 第 1 节](004-truncation.md)，$`A\mathfrak S`$ 一致有界，且 $`AM/n=A\mathfrak S+o(1)`$。这就证明了移位平均的结论。中心则可能有 $`\mathfrak S(n)\asymp h`$，还需利用截尾。

## 2. 当中心差值为正时，哪些素因子还能存在

为避免和 $`W`$ 混淆，将 [004 第 2 节](004-truncation.md) 的除数总权改记为 $`Z_0`$。以下只考虑 $`d\mid n`$，置

```math
w(d)=\frac{\mu^2(d)}{\varphi(d)},\quad
Z_0=\sum_{d\mid n}w(d)=\prod_{p\mid n}\frac p{p-1},\quad
B=\prod_{p\nmid n}\left(1-\frac1{(p-1)^2}\right).
```

于是 $`\mathfrak S(n)=BZ_0`$，$`0< C\le B\le1`$，$`Z_0\ll h`$。记 $`Q=\lfloor\log_2(n+2)\rfloor^2\asymp H^2`$，

```math
E=\sum_{d\mid n,\ d\le Q}w(d)\sqrt{d/Q},\qquad
U=\sum_{d\mid n,\ d>Q}w(d),\qquad
\Delta=M(n)/n-S_W(n).
```

由 004 的绝对误差估计，

```math
\Delta=\mathfrak S(n)-S_W(n)-BU+O(E+H^{-1}),
\qquad E\ll 1,\qquad E\log Q\ll 1+Z_0.
```

这里可写 $`H^{-1}`$，因为 [001 第 2 节](001-multiples-of-six.md) 分部求和后的指数和误差为 $`O(n/H^{12})`$，弧长 $`O(Q^2/n)`$，除以 $`n`$ 后的相位误差为 $`O(Q^3/\sqrt n)`$。由第 1 节，沿任何 $`\Delta\ge0`$ 的序列都有

```math
U\ll Z_0/h.
```

**利用这个必要条件。** 给定 $`y>2`$，令 $`D`$ 为所有整除 $`n`$ 且超过 $`y`$ 的素数。写 $`\lambda=\sum_{p\in D}1/(p-1)`$，$`Z_D=\prod_{p\in D}p/(p-1)`$。若 $`y^k>Q`$ 且 $`\lambda\ge k/(y-1)`$，则

```math
\frac{U}{Z_0}\ \ge
\frac{(\lambda-k/(y-1))^k}{k!\, Z_D}.
```

确实，从 $`D`$ 依次取 $`k`$ 个不同素数，每步可用的权重和都至少是括号中的数。除以 $`k!`$ 消去顺序。集合外可以自由乘上任意平方自由因子，只要它整除 $`n`$，因此另得乘数 $`Z_0/Z_D`$。这一步的有限重数核验见文末。

先取固定 $`0<\delta<1`$，$`y=H^\delta`$，固定整数 $`k>2/\delta`$。由 [Mertens 乘积公式](https://dms.umontreal.ca/~andrew/Courses/Chapter2.pdf#page=16) 及 $`p>H`$ 时的对数预算，$`Z_D\ll_\delta1`$。所以

```math
\lambda\ll_\delta h^{-1/k}+k/(y-1)=o(1/b).
```

再令 $`y=H^{(2+\epsilon)/b}`$，$`k=\lfloor\log Q/\log y\rfloor+1`$，其中 $`\epsilon>0`$ 固定。此时 $`Z_D\ll b`$，且

```math
k\sim\frac{2b}{2+\epsilon},\qquad
k\log k\sim\frac{2}{2+\epsilon}\log h.
```

若沿某条子列 $`\lambda`$ 有正下界，则 $`U/Z_0\ge h^{-2/(2+\epsilon)+o(1)}`$，与 $`U/Z_0\ll 1/h`$ 矛盾。因此 $`\lambda=o(1)`$，$`Z_D=1+o(1)`$。其余素数全取，用 Mertens 公式后令 $`\epsilon`$ 趋零，在 $`\Delta\ge0`$ 的范围内得到

```math
Z_0\le (2e^\gamma+o(1))h/b.
```

## 3. 截点附近的项不改变常数

继续假设 $`\Delta\ge0`$。把 $`w(d)/Z_0`$ 当作概率，每个 $`p\mid n`$ 以概率 $`1/p`$ 独立入选，见 [008](008-divisors.md)。于是

```math
\mathbb E\log d=\sum_{p\mid n}\frac{\log p}{p}=o(h).
```

事实上，$`p\le H^\delta`$ 的贡献由 [Mertens 估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 至多为 $`\delta h+O(1)`$。从 $`H^\delta`$ 到 $`H`$ 用上一步的固定 $`\delta`$ 结论控制，贡献为 $`o(h)`$。超过 $`H`$ 的贡献至多为 1。令 $`\delta`$ 趋零，便有 $`\sum_{d\mid n,\ d>H}w(d)=o(Z_0)`$。

还需从 $`E=O(1/b)`$ 改进到 $`E=o(1/b)`$。沿用 004 的分拆，在 $`E\log Q`$ 中写 $`\log Q=\log(Q/d)+\log d`$。第一部分是 $`O(1)`$。第二部分写 $`d=pe`$。对 $`p>\sqrt H`$，用 004 的 $`F(X)\ll1`$，贡献至多

```math
\ll\sum_{p\mid n,\ \sqrt H< p\le Q}\frac{\log p}{p-1}
=o(h/b)
```

这里用第 2 节的 $`\delta=1/2`$。对 $`p\le\sqrt H`$ 改成先固定 $`e`$，内和放宽为

```math
\sum_{p\le\min(\sqrt H,Q/e)}
\frac{\log p}{p-1}\sqrt{\frac{p}{Q/e}}
\ll \min\left(1,\sqrt{\frac{\sqrt H\,e}{Q}}\right).
```

该界由切比雪夫估计分部求和得到。$`e\le H`$ 时右端为 $`O(H^{-1/4})`$，$`e>H`$ 时外层总权为 $`o(Z_0)`$。所以这部分也为 $`o(h/b)`$。除以 $`\log Q`$ 完成改进。现在第 1 节和 $`B\le1`$ 给出

```math
\Delta\le (2e^\gamma\log17+o(1))/b.
```

## 4. 反向构造

固定 $`0< c<2`$，令 $`X`$ 趋于无穷，置 $`h_X=\log X`$、$`b_X=\log h_X/\log\log h_X`$。取

```math
y=X^{c/b_X},\qquad
n=\prod_{p\le y}p\ \cdot\!\!\!\prod_{X/16< p\le 17X/16}p .
```

两段最终不交。素数定理给 $`H\sim X`$，故 $`h\sim h_X`$，$`b\sim b_X`$。第 1 节的固定比例区间估计也适用于端点改动 $`o(X)`$ 的情形，由固定区间夹逼即可。因此

```math
Z_0\sim c e^\gamma h/b,\quad B\to1,\quad
\log(\mathfrak S(n)/S_W(n))=(\log17+o(1))/h.
```

要使这一族给出下界，需要证明 $`E+U=o(1/b)`$。在第 3 节的概率下写 $`d=d_0d_1`$，两因子分别来自低、高两段，互相独立。则

```math
(E+U)/Z_0=\mathbb E\min(1,\sqrt{d/Q}).
```

高段选到两个或更多素数的概率为 $`O(h^{-2})`$，可用入选的无序素数对数目的期望上界。恰选一个的概率为 $`O(1/h)`$，条件期望为 $`o(1)`$，因为 $`d_1\ll H`$，而 $`\mathbb E\log d_0\ll\log y=o(h)`$ 给出 $`\Pr(d_0>\sqrt H)=o(1)`$。

高段一个也没选时，令 $`s=\log b_X/\log y`$，最终 $`0< s<1/2`$。此时

```math
\mathbb E\min(1,\sqrt{d_0/Q})\le Q^{-s}\mathbb E d_0^s,\qquad
\log\mathbb E d_0^s
\le\sum_{p\le y}\frac{p^s-1}{p}\ll b_X .
```

最后一步用凸性 $`p^s-1\le (b_X-1)\log p/\log y`$ 和 Mertens 估计。又 $`s\log Q=(2/c+o(1))\log h`$，所以这个期望至多是 $`h^{-2/c+o(1)}=o(1/h)`$。三类相加就得到所需的 $`E+U=o(1/b)`$。故沿构造序列 $`b\Delta\to c e^\gamma\log17`$，让 $`c`$ 从下方趋于 2 即得上极限。

## 5. 同一个合数权

在 [009](009-marks.md) 中只改 $`W`$ 和参数，两端固定 $`u=1`$，令

```math
f=(a-V_1)/H,\qquad R_f(m)=\sum_x f(x)f(m-x).
```

由 $`\log W\le H(\log4)/16`$，素数与筛权卷积用的模数至多 $`n^{1/12+(\log4)/16}`$，严格小于 Bombieri–Vinogradov 定理允许的水平。两筛权的中国剩余定理取整误差至多 $`O(H^2 n^{1/6+(\log4)/16})=o(n)`$。标记素数仍大于 $`H^{20}`$，与 $`W`$ 互素，$`W/\varphi(W)\asymp h`$。因此 009 第 3 至 5 节的调参、主项和绝对权重界全部适用。

于是对题面的积分实部 $`J`$，

```math
R(m)=H^2 R_f(m)+n S_W(m)+o(n),
\qquad J=H^2(R_f(n)-AR_f)-n\Delta+o(n).
```

特别地，$`J\ge H^2(R_f(n)-AR_f)-o(n)`$。对每个 $`d=2^j`$，平移第一个坐标后有

```math
2R_f(n)-R_f(n+d)-R_f(n-d)
=-\sum_x g_d(x)g_d(n-d-x),
\quad g_d(x)=f(x+d)-f(x).
```

这里反射关于 $`(n-d)/2`$。每个非固定点的二元轨道给出 $`-2g_d(x)g_d(n-d-x)`$，可以为负。例如取抽象权 $`f(1)=1`$、$`f(n-1)=-1`$、其余为零，在 $`n\ge8`$、$`1\le d\le\sqrt n`$ 时左端为 $`-4`$。因此平移本身没有给出正性。这个例子只检验恒等式，不符合本节的算术权。下一步要用合数分解去估计两处差分同号的配对。对中心截尾节省很大的整数，仍可保留 $`-n\Delta`$。

## 核验范围

[Distinct.lean](../lean/Distinct.lean) 的 `BOC.Distinct.point_one` 以给集合标记一个元素的双射核对重数，`BOC.Distinct.mass_lower` 对有限非负权证明第 2 节的不同元素乘积下界。Lean 4.36.0，Mathlib 版本同 009，严格选项如下，只用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Distinct.lean
```

极限常数、主弧和算术卷积均为纸面推导。原题未证。
