# 204 · 用真实赋值分布缩短二进尺度区间

2026-12-16 · [题面](../README.md) · [预筛](202-sieve-end.md) · [插值](203-scale-grid.md) · [Lean](../lean/GeoTail.lean)

[203](203-scale-grid.md) 为了对整个截断多项式精确插值，采样点要接近几何端 1。本篇直接计算每个单项式的误差，得到一个概率公式。对真实整数行，比较两种分布的均值即可把采样上端降到 $`3/4`$。同一规则如果继续降到 $`1/2`$，则会损失整个几何主项。

## 1. 新的尺度

在 [202](202-sieve-end.md) 的定义中只改预筛参数及后续取样。令

```math
 H=\log n,\quad h=\log H,\quad u=\lceil h^A\rceil,\quad
 L=\log u,\quad Y=n^{1/u},\quad \beta=(H^2V^2)^{-1}.
```

$`A\ge1`$ 为足够大的固定常数。仍有 $`\beta\sim e^{2\gamma}/u^2`$。202 的分组及式 (3) 仍成立，因为 $`u`$ 是 $`h`$ 的固定次幂，组数仍为 $`O(h)`$，$`Y`$ 超过 $`H`$ 的任意固定次幂。特别地，202 的式 (1)、(4) 继续成立。

固定 $`0 < b < 1`$，取

```math
 s=\sqrt{1-b},\qquad \kappa=2\,{\rm artanh}\,s,\qquad
 d=2\left\lceil L/\kappa\right\rceil,\qquad a=b/d^2.
```

仍按 203 第 1 节取 $`[a,b]`$ 上的 $`d+1`$ 个极值点 $`z_i`$ 和双端权 $`w_i=l_i(0)-\beta l_i(1)`$。总变差有界，因为两项上界分别是 $`O(1)`$ 和 $`O(\beta e^{d\kappa})=O(1)`$。这里没有对 $`F_w`$ 作次数截断。

**纸面结论。** 若 $`s\kappa < 1`$，对每个中心及移位和数一致有

```math
 \frac{H^2}{n}\left(
 F_w(0)-\beta F_w(1)-\sum_i w_i F_w(z_i)\right)=o(1).\qquad (1)
```

因此 [203 式 (1)](203-scale-grid.md) 中恢复 $`J(n)/n`$ 的等式仍成立。若 $`s\kappa>1`$，则 (1) 左侧为 $`-(1+o(1))\mathfrak S(w)`$。临界等号留待检验。取 $`b=3/4`$ 时 $`s\kappa=(\log 3)/2 < 1`$，只用 $`\log_2(4/3)`$ 至 $`\log_2(4d^2/3)`$ 的二进尺度。取 $`b=1/2`$ 时 $`s\kappa>1`$，因为 $`{\rm artanh}\,s>s`$。两项都是对上述节点及次数的判断。

## 2. 插值误差的精确概率

在每个节点独立取正整数随机变量 $`G_i`$，令

```math
 \Pr(G_i=j)=(1-z_i)z_i^{j-1},\quad j\ge1,\qquad
 S=\sum_iG_i,\qquad \rho=\prod_i\frac{z_i}{1-z_i}.
```

对任意非负整数 $`k`$ 有

```math
 \boxed{\displaystyle
 \mathbf1_{k=0}-\beta-\sum_i w_i z_i^k
 =-\rho\Pr(S=k)-\beta\Pr(S\le k).}\qquad (2)
```

令 $`\Omega(X)=\prod_i(X-z_i)`$，$`I`$ 为对变量 $`X`$ 的节点插值算子。直接通分，

```math
 \frac1{1-Xt}-I\left(\frac1{1-Xt}\right)
 =\frac{t^{d+1}\Omega(X)}{(1-Xt)\prod_i(1-z_i t)} .
```

事实上左边乘 $`1-Xt`$ 后是次数至多 $`d+1`$ 的多项式，在全部节点取零，在 $`X=1/t`$ 取 1。右边提出概率生成函数 $`\prod_i t(1-z_i)/(1-z_i t)`$，在 0 和 1 的剩余因子分别为 $`-\rho`$ 和 $`1/(1-t)`$，因为 $`d`$ 为偶数。逐项取系数得到 (2)。特别地，同一和数全部行的误差同号。

还需要 $`\rho\ll_b\beta/d`$。用 [203](203-scale-grid.md) 的线性坐标 $`x`$，节点多项式正比于 $`(x^2-1)U_{d-1}(x)`$，其中 $`U`$ 为第二类 Chebyshev 多项式。这由两端及内部零点立得。在 $`|x|=\cosh v`$ 处其绝对值为 $`\sinh v\,\sinh(dv)`$。两个外点的 $`v`$ 分别为 $`2\,{\rm artanh}(1/d)`$ 和 $`\kappa+O_b(d^{-2})`$。取比便得所需界。

最后由余弦节点的黎曼和，

```math
 \frac{\mathbb E S}{L}\longrightarrow
 \frac{2}{\kappa\pi}\int_0^\pi
 \frac{dt}{1-b(1+\cos t)/2}=\frac{2}{s\kappa}.
```

最后一步令 $`y=\tan(t/2)`$ 即得。对任意固定 $`\varepsilon>0`$，$`S`$ 偏离均值超过 $`\varepsilon L`$ 的概率为 $`O(u^{-c})`$，这里及下文 $`c>0`$ 可随固定参数改变。因为 $`z_i\le b < 1`$，各项对数矩母函数在零点的一个固定邻域有一致有界的二阶导数。减掉均值后总对数矩母函数为 $`O_b(Lt^2)`$，取正负两个足够小的固定 $`t`$ 用指数矩界即可。

## 3. 真实行上的素因子数

在保留下来的整数行中均匀取 $`x`$，令 $`K=k_x`$。对每个固定 $`0 < \varepsilon < 1`$，证明

```math
 \Pr(K>(2+\varepsilon)L)\ll u^{-c},\qquad
 \Pr(K < (2-\varepsilon)L)=o(1).\qquad (3)
```

先去掉两端有公共素因子的行。按 202 第 3 节，它们占比小于任意固定负幂 $`u^{-B}`$。以下计数始终用原保留行数作分母。取 $`Z=n^{1/L^2}`$，令 $`T`$ 计数 $`Y < p\le Z`$ 中整除 $`x(w-x)`$ 且不整除 $`w`$ 的素数。对 $`1\le r\le L`$，展开组合数，使用 [202 式 (3)](202-sieve-end.md) 得

```math
 \mathbb E\binom{T}{r}\le
 (1+O(u^{-100}))\frac{M^r}{r!}+O(n^{-0.3}),
 \qquad M=\sum_{\substack{Y < p\le Z\\p\nmid w}}\frac2p
 =2L+O(\log L).
```

此处 $`T`$ 在全部保留行上定义。每个平方自由模数至多 $`Z^r\le n^{1/L}`$，每个产生 $`2^r`$ 个类，分母 $`F_w(1)\gg n/H^2`$。这说明累计取整误差可用上式，$`M`$ 用 Mertens 及 $`w`$ 的大素因子个数估计。取 $`r=1`$ 时主项双向成立，结合二阶矩得方差 $`O(L)`$。因 $`K\ge T-2`$，Chebyshev 不等式给出 (3) 的第二条。

对 $`T>(2+\varepsilon/2)L`$，取 $`r=\lfloor\varepsilon L/4\rfloor`$。用 $`r!\binom{T}{r}\ge(T-r)^r`$，上述主项给出的概率至多为常数倍的

```math
 \left(\frac{2+o(1)}{2+\varepsilon/4}\right)^r\ll u^{-c}.
```

若大于 $`Z`$ 的不同素因子超过 $`\varepsilon L/2`$ 个，取最小的 $`r'=\lfloor\varepsilon L/16\rfloor`$ 个。其积至多为 $`n^{1/4}`$，按 202 第 3 节再筛一次，概率上界为

```math
 \ll\frac{(2\sum_{Z < p\le n}1/p)^{r'}}{r'!}+n^{-0.1}
 \le\frac{(O(\log L))^{r'}}{r'!}+n^{-0.1}.
```

这小于任意固定负幂 $`u^{-B}`$。在无公共因子的行上，$`K+2`$ 正是两组不同素因子数之和。得到 (3) 的第一条。指数 $`c`$ 可在选择 $`A`$ 之前固定，因为上面两类指数衰减只依赖 $`\varepsilon`$ 和节点上端。

## 4. 两种分布在哪一侧

令 $`S,K`$ 相互独立。把 (2) 以实际行平均，(1) 左边恰等于

```math
 -\frac{H^2 F_w(1)}n\big(\rho\Pr(S=K)+\beta\Pr(S\le K)\big).
```

当 $`2/(s\kappa)>2`$，在两个极限之间选 $`2+\varepsilon`$。由 (3) 和第 2 节的偏差界，$`\Pr(S\le K)\ll u^{-c}`$。因 $`\beta H^2F_w(1)/n\ll h`$，取固定 $`A>1/c`$ 即得 (1)。

反之，在两个极限之间选 $`2-\varepsilon`$，得到 $`\Pr(S\le K)=1-o(1)`$，且 $`\rho/\beta=o(1)`$，从而损失整份奇异级数的主项。在中心减移位后这项也不能一致忽略。当中心取前若干个素数的乘积并令因子个数趋于无穷时，$`\mathfrak S(n)`$ 趋于无穷，移位平均却由 [004](004-truncation.md) 一致有界。

以上说明在哪些尺度上可以无损恢复 [203 第 4 节](203-scale-grid.md) 的有向和。这个和的逐偶数下界依然未知。下一步应直接检验尺度上的算术估计，尤其要区分典型赋值与很少的零赋值行。

[GeoTail.lean](../lean/GeoTail.lean) 在 [009](009-marks.md) 的严格环境通过 8 条声明，仅用标准三公理。核验分式差分、误差符号及合并、区间拆分、均值阈值和生成函数代数。完整概率表示、集中估计与筛法应用均为纸面论证，尚未证明原命题。
