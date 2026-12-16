# 436 · 同一个素数处检验全部反射表的缺行

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightHarrier.lean)

[435](435-height-osprey.md) 的两份近满样本连任意固定阶的加性均匀性也能配准。现在加入一个对**整数标签**的检验。它可以在不查询另一份样本的情况下检出缺行。用同一个素数处还可直接构造完整输入全圆差的单侧近似。系数只需对数幂大小，形成系数的过程包含可变模数的幂运算。

## 1. 费马余数的真零点

令 $`H=\log n`$，对 $`2\le t\le12n`$ 取

```math
 a_t=(2^t-2)\bmod t\in[0,t).
```

素数必给零。对任意固定 $`A\ge1`$，给零的合数共有 $`O_A(nH^{-A})`$ 个。下面给出足够用的初等证明。

置 $`T=H^{A+2},C=3A+8,Z=H^C`$。所有素因子都不超过 $`Z`$ 的数，用 $`\sigma=1-1/(2C)`$，其个数至多为

```math
 (12n)^\sigma\prod_{p\le Z}(1-p^{-\sigma})^{-1}
 \le (12n)^\sigma\exp(O_C(\sqrt H)).
```

乘积只取素数，对数用 $`\sum_{j\le Z}j^{-\sigma}`$ 控制。其余合数取一素因子 $`p>Z`$，令 $`d`$ 为 2 模 $`p`$ 的乘法阶。若 $`d\le T`$，则 $`p`$ 整除 $`\prod_{1\le j\le T}(2^j-1)`$，只有 $`O(T^2)`$ 种可能，倍数共 $`O(nT^2/Z)`$ 个。若 $`d>T`$，写 $`t=pk`$，因 $`d\mid p-1`$ 且 $`d\mid t-1`$，有 $`d\mid k-1`$。合数条件排除 $`k=1`$，每个 $`p`$ 只剩至多 $`12n/(pT)`$ 个选择，总共 $`O(nH/T)`$。合并即得。

## 2. 一次同时比较

令 $`L=H^{A+2}`$，在 $`[L,2L]`$ 内取素数 $`\ell`$。以两点距离一放置整数矩阵 $`T_0=\mathrm{diag}(a_t)`$，记其秩为 $`r`$，至少 $`a_4\ne0`$。取 $`\lambda=1/\log L`$，定义

```math
 D_\ell=\mathcal H(T_0)-P_{\lambda,\ell}(T_0),\qquad
 B_\ell=\frac{r D_\ell}{1-e^{-1}} .
```

由 [12 月 14 日稿的两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，$`\mathcal H(T_0)=\log r`$。若正余数中有 $`b_\ell`$ 个被 $`\ell`$ 整除，则

```math
 e^{P_{\lambda,\ell}(T_0)}
 =\sum_{a_t>0}\ell^{-\lambda v_\ell(a_t)}
 \le r-(1-e^{-1})b_\ell,\qquad b_\ell\le B_\ell.
```

后一步用 $`-\log x\ge 1-x`$。各处两点值确定，无须再对泛函取平均。由[同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L213-L239)及 $`\|T_0\|_{\rm F}\le(12n)^{3/2}`$，

```math
 \sum_{L\le\ell\le2L} D_\ell\le\lambda\log\|T_0\|_{\rm F}
 \ll H/\log L,\qquad
 \mathbb E_\ell B_\ell\ll nH/L. \qquad (1)
```

均值用素数定理。直接数每个正余数的素因子也能得到同阶的 $`b_\ell`$ 均值。这里 (1) 还控制连续尺度下的损失量。以 $`1-O(1/H)`$ 的概率，$`B_\ell\le nH^{-A}`$。这样的一个素数处可以同时用于下面所有表。

## 3. 对每张表读出缺行

定义 $`F_\ell(t)={\bf1}_{\ell\mid a_t}`$。给整数行集 $`I`$ 以及 $`j`$ 个单射 $`t_i:I\to[2,12n]`$，记

```math
 R_\ell=\sum_{y\in I}\prod_{i=1}^j F_\ell(t_i(y)),\quad
 R=\sum_{y\in I}\prod_{i=1}^j P(t_i(y)),\qquad
 0\le R_\ell-R\le j(B_\ell+O_A(nH^{-A})). \qquad (2)
```

$`P`$ 是素数指示。每个单射只会拉回每个误报标签一次。这里对表的选择没有独立性假设，甚至可在知道 $`\ell`$ 后挑选。

对每行取一行矩阵 $`(a_{t_1(y)}\bmod\ell,\ldots,a_{t_j(y)}\bmod\ell,\ell)`$，在两点都用互不相交的坐标做直和 $`Z`$。每块的局部指数只有零或一，故对非空表

```math
 R_\ell=\frac{|I|-e^{P_{1,\ell}(Z)}}{1-\ell^{-1}} . \qquad (3)
```

空表直接取零。附加一列零一观测 $`X(y)`$ 到各自的行块，(3) 就只数 $`X(y)=0`$ 的行。若观测为完整命中的子集，则读数等于实际漏行数加 $`R_\ell-R`$。

以 434 的 $`I_n`$ 为行集，用四个标签 $`y,u-y,n-y,w-n+y`$，$`X`$ 为样本反射交叠的逐行命中，取 $`A=6`$。完整输入的缺行读数对所有远表同时为 $`O(nH^{-6})`$。正样本也如此，因删去的每个近端的反射都是合数，远端没有删点。负样本则由 [434 式 (2)](434-height-avocet.md)，对远表抽样有

```math
 \frac{H^4}{n\rho^2}\cdot\text{缺行读数}\ \longrightarrow+\infty
 \quad\text{依概率}.
```

这检验了中心边的遗漏。若检验单表自身的完整性，用前两个标签和单端行命中即可。形式上同样由 (2) 控制误报。

## 4. 不预选好素数处的单侧近似

直接在题面截断内用有序对。对 $`v=n`$ 或任一非零移位，令 $`I(v)`$ 为 $`y,v-y`$ 都在 $`(n^{1/3},n]`$ 的整数行，取两标签 $`y,v-y`$，记 (2) 中的计数为 $`R_\ell(v),R(v)`$。令 $`\Delta`$ 为中心减非零移位平均。由 [003 第 2 节](003-energy.md) 的上筛和 [316 第 3 节](316-height-row.md) 的换权，

```math
 J(n)/n=\frac{H^2}n\Delta R-\Delta M(n)/n+o(1).
```

这里 $`R`$ 是无权计数，$`\Delta M`$ 仍为实际主弧差。取 $`A=6`$。设

```math
 V_\ell=\frac{H^2}n\big(\Delta R_\ell-2B_\ell\big),\qquad
 V=\max_{L\le\ell\le2L,\ \ell\ \mathrm{prime}}V_\ell .
```

中心可能高估，故扣掉两份误报预算。移位的高估只会降低结果。于是每个 $`V_\ell`$ 都至多为 $`H^2\Delta R/n+O(H^{-4})`$。反向在 (1) 给出的任一好素数处，移位高估和中心扣除合计也只花 $`O(H^{-4})`$。得到

```math
 |V-H^2\Delta R/n|\ll H^{-4}.
```

因此充分条件是对每个充分大偶数，在这段素数处找到**一个**使得

```math
 \boxed{V_\ell\ge\Delta M(n)/n-1/2304.} \qquad (4)
```

这次可以只找一个，因为误报已按本处的实际损失扣除。高度比较给出了误报小的地方，未证明这些地方有足够多的共同零点。零点的判别用到了对每个不同整数取模的费马余数，不能把它们当成固定小模数的周期数据。

Lean 核验素数余数、阶的整除传递、局部损失、单射计数和余量等有限结论。伪素数计数、高度比较、整体矩阵、概率及渐近归约为纸面证明。下一步将平移造成的余数变化写成对商数的约束，检查能否在不预先判定中心素性的情况下控制这些共同零点。
