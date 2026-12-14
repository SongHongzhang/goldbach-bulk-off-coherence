# 044 · 主弧损失有界时奇异级数能有多大

2026-12-14 · [题面](../README.md) · [前一篇](043-moving-prime.md) · [Lean](../lean/PrimeTail.lean)

[043](043-moving-prime.md) 中，一个指数矩给出了带有第二项常数的构造。这里从截尾的另一侧证明该常数对**主弧本身**是锐的。论证不要求存在实零点，也不假设冻结命题。

## 1. 结论

仍用题面的主弧，令 $`n`$ 趋于无穷且为偶数。记

```math
 H=\log n,\quad h=\log H,\quad k=\log h,\quad t=\log k,
 \quad G_c(h)=2h(t-c)/k .
```

沿用 [004](004-truncation.md) 的 $`M(n)`$、$`\mathfrak S(n)`$ 和 $`W=n/\varphi(n)`$。令 $`\Delta(n)=\mathfrak S(n)-M(n)/n`$。对任意固定 $`C_0>0`$，有以下纸面结论

```math
 \limsup_{\substack{n\to\infty,\ 2\mid n\\\Delta(n)\le C_0}}
 \left(\frac{k\,\mathfrak S(n)}{2e^\gamma h}-t\right)=-1.
 \qquad (1)
```

将括号中的奇异级数换成 $`W`$，结论也成立。更具体地，对任意固定 $`c<1`$、$`A>0`$，只要 $`W\ge e^\gamma G_c(h)`$，最终就有

```math
 \Delta(n)\ge k^A .
 \qquad (2)
```

反方向，对任意固定 $`c>1`$，存在一列偶数满足 $`\Delta(n)=o(1)`$ 和 $`\mathfrak S(n)=e^\gamma G_c(h)+O(1)`$。

## 2. 总权重决定一个下界

对有限素数集 $`S`$，各素数 $`p`$ 以概率 $`1/p`$ 独立选入乘积 $`V_S`$，记 $`W_S=\prod_{p\in S}(1-1/p)^{-1}`$。令 $`T_y`$ 为所有不超过 $`y\ge2`$ 的素数。对任意 $`x>0`$ 有

```math
 W_S\ge W_{T_y}
 \quad\Longrightarrow\quad
 \Pr(V_S>x)\ge\Pr(V_{T_y}>x)-O(1/y).
 \qquad (3)
```

这是 [008](008-divisors.md) 的集合比较所没有给出的方向。只知道相同的总权重下界，没有假设 $`S`$ 包含 $`T_y`$。

给每个素数分配长度 $`a_p=-\log(1-1/p)`$。公共素数在两边同步抽取。将 $`S\setminus T_y`$ 的各段从零开始首尾相接，作为行。将 $`T_y\setminus S`$ 的各段也从零开始首尾相接，作为列。由假设，行的总长度不小于列的总长度。超出部分用一个附加列补足，它不对应任何素数。

行列交叠的小段长度若为 $`b`$，独立地以概率 $`1-e^{-b}`$ 标记。一个素数被选取当且仅当对应的行或列有标记。同一边的各段互不相交，故选取独立，概率恰为 $`1-e^{-a_p}=1/p`$。

如果每行至多收到一个标记，则每个被选取的非附加列都可以匹配到不同的被选取行。行素数都超过 $`y`$，因此 $`V_S\ge V_{T_y}`$。某行重复命中的概率至多是其中各小段两两同时命中的概率之和。由 $`1-e^{-b}\le b`$，这个和至多为 $`a_p^2`$。对行求和得

```math
 \sum_{p\in S\setminus T_y}a_p^2
 \le\sum_{m>y}(m-1)^{-2}\ll 1/y.
```

这就证明了 (3)。误差只用行素数，列中的小素数不会带来固定损失。

## 3. 初段素数的大偏差

固定任意实数 $`c`$，令 $`g=G_c(h)`$、$`y=e^g`$、$`Q=\lfloor\log_2(n+2)\rfloor^2`$。将证明

```math
 \log\Pr(V_{T_y}>Q)
 =-k+(1-c+o(1))\,\frac{k}{t}.
 \qquad (4)
```

记 $`X=\log V_{T_y}/g`$，$`u=\log Q/g=k/(t-c)+O(1/g)`$。设 $`a_p'=\log p/g`$，定义对数矩母函数

```math
 L(r)=\log\mathbb E e^{rX}
 =\sum_{p\le y}\log\left(1+\frac{e^{r a_p'}-1}{p}\right).
```

对于 $`|r-t|\le1`$ 一致地有

```math
 L(r)=\int_0^r\frac{e^z-1}{z}\,dz+o(1),\qquad
 L'(r)=\frac{e^r-1}{r}+o(1).
 \qquad (5)
```

第一式中去掉外层对数、保留一次项的误差为 $`O((r/g)^2)`$，因为 $`p^{r/g}-1\le (r/g)(\log p)p^{r/g}`$ 且最终 $`2r/g\le1/2`$。随后照 043 式 (8) 用 [Mertens 的带对数估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 分部求和，代价 $`O(e^r/g)`$。对导数，精确的单项是 $`a_p'e^{ra_p'}/(p-1+e^{ra_p'})`$，把分母换成 $`p`$ 的总误差至多

```math
 \frac1g\sum_p\frac{\log p}{p^{3/2}}=O(1/g).
```

再用同一估计对 $`e^{rw/g}/g`$ 分部求和，主项为 $`\int_0^1 e^{rv}dv`$。这里 $`w`$ 是对数坐标。

由指数矩在 $`r=t`$ 的上界，$`\log\Pr(X>u)\le L(t)-tu`$，即 (4) 的上界。为了得到下界，选 $`r`$ 使

```math
 L'(r)=u+3\sqrt u .
```

这样的 $`r=t+o(1)`$ 存在。对任意固定 $`0<\eta<1`$，由 (5)，$`L'(t\pm\eta)/u\to e^{\pm\eta}`$，而目标值与 $`u`$ 的比趋于 1。$`L'`$ 连续且严格递增。

在每个样本上乘权 $`\exp(rX-L(r))`$。新概率下选取仍然独立，选入概率变为 $`e^{ra_p'}/(p-1+e^{ra_p'})`$。于是 $`X`$ 的新均值是 $`L'(r)`$，新方差至多为新均值，因为 $`0\le a_p'\le1`$。由切比雪夫不等式，区间 $`u< X< u+6\sqrt u`$ 的新概率最终至少为 $`1/2`$。还原概率得

```math
 \Pr(X>u)\ge \tfrac12\exp\big(L(r)-r(u+6\sqrt u)\big).
```

由于 $`L(r)=(1+o(1))k/t`$、$`ru=k+(c+o(1))k/t`$、$`r\sqrt u=o(k/t)`$，这就证明了 (4)，其中严格大于号也得到保留。

## 4. 回到原题中心主弧

先证 (2)。固定 $`c< c'<1`$，在 (3)、(4) 中取 $`g=G_{c'}(h)`$，令 $`S`$ 为 $`n`$ 的素因子集。由 Mertens 乘积公式，

```math
 W_{T_y}=e^\gamma G_{c'}(h)+O(1)
 \le e^\gamma G_c(h)\le W_S
```

最终成立，因为两尺度之差为 $`2h(c'-c)/k\to\infty`$。$`1/y`$ 比 (4) 的尾概率小得多。于是用 004 第 2 节的记号，

```math
 U=W_S\Pr(V_S>Q)
 \ge\exp\left((1-c'+o(1))\,\frac{k}{t}\right).
```

这里 $`\log W_S\ge k-O(t)`$，$`t=o(k/t)`$。由 004，存在绝对常数 $`C_1>0`$ 使 $`\Delta(n)\ge C_1 U-O(1)`$。因 $`(k/t)/\log k\to\infty`$，得到 (2)。

再固定 $`c>1`$，让实参数 $`h_0`$ 趋于无穷，以 $`y=\exp(G_c(h_0))`$ 构造

```math
 n=2^j\prod_{p\le y}p,\qquad \log n=e^{h_0}+O(1).
```

切比雪夫估计保证可以选取非负整数 $`j`$，因为 $`y=o(e^{h_0})`$。有 $`h=h_0+O(e^{-h_0})`$，故 $`G_c(h)=G_c(h_0)+o(1)`$。由 004 的绝对误差估计和 043 式 (7)–(9) 的指数矩计算，

```math
 |\Delta(n)|\ll W_{T_y}\mathbb E\min(1,\sqrt{V_{T_y}/Q})+o(1)=o(1).
```

这里 $`\log Q=2h_0+O(1)`$，因此 043 式 (9) 的同一指数成立。又 $`\mathfrak S(n)=W_{T_y}(1+O(1/y))=e^\gamma G_c(h)+O(1)`$。让 $`c`$ 从上方趋于 1，给出 (1) 的下界。上界由 $`\mathfrak S(n)\le W_S`$ 及 (2) 让 $`c`$ 从下方趋于 1 得到。

## 5. 核验范围

[PrimeTail.lean](../lean/PrimeTail.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/PrimeTail.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.PrimeTail.matchMass | 行和至多 1、列和至少 1 的非负矩阵对两组对数权的比较 |
| BOC.PrimeTail.pairBudget | 一行各小段的成对概率乘积之和不超过行长的平方 |
| BOC.PrimeTail.tilt | 给定换权后的总量和二阶中心矩界，恢复原权下严格越过左端点的质量下界 |

独立样本的构造、矩母函数估计、极限和主弧归约仍属纸面论证。(1) 的锐性只涉及 $`\Delta`$，没有把某个实零点强制要求的导子素因子全部放入构造。下一步将 (2) 与 [039](039-arc-residue.md) 的负修正配合，并核对趋零误差能否小于第二项留下的余量。冻结命题未证。
