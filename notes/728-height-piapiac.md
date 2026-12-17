# 728 · 一张三十行分块矩阵，二进局部值与实高度同向读出中心减移位

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightPiapiac.lean)

仍用 [724](724-height-dwarfjay.md) 的 $`T`$，满足 [725 第 1 节](725-height-purplishjay.md) 的分母界。共用左端相乘取共轭，$`(\alpha\beta)\overline{\alpha\gamma}=\beta\bar\gamma`$，会失去左端。下面保留**一次左端**，并在同一张矩阵的两个位置做直和。所有一般估计均为纸面推导。

## 1. 三个下标，一个块

设 $`X\le n< 2X`$ 为偶数，$`N=4X`$，$`H=\log N`$。对每个冻结正负幂步 $`s`$，令

```math
 x+y=n,\qquad z=y+s,\qquad x,y,z\in[3,n]\text{ 均为奇数},\qquad
 w=\lfloor N\log x\log y\rfloor .
```

记 $`p_u=[u\text{ 是素数}]`$，$`U(u)=e(T(u)/u)`$，$`(\alpha,\beta,\gamma)=(U(x),U(y),U(z))`$。取以下行向量的直和，右列是份数。**每份各占独立的行、列。**

```math
 \begin{array}{c|r}
 (2,1-\alpha,1-\gamma)&2\\ ((1+\alpha)(1+\beta))&4\\ (1,1-\alpha\gamma)&8\\ (1,1-\alpha)&6\\ (1,1-\beta)&8\\ (1,1+\gamma)&2
 \end{array}
```

每个三元组再重复 $`w`$ 次得到整矩阵 $`Y`$，系数在分圆域。记 $`B=\sum w`$，$`R=N\#\{s\}`$。令

```math
 A=\sum w(p_x+p_y),\qquad D=\sum w p_x(p_y-p_z).
```

## 2. 有限处的精确公式

每个非平凡奇阶单位根 $`u`$ 的 $`1+u`$ 为代数单位，见 [465](465-height-potoo.md)。故 $`Y`$ 秩为 $`30B`$。每个奇有限处所有行都是本原的。在任一二进处，$`u\ne1`$ 时 $`1-u`$ 和 $`1+u`$ 同为单位。于是第一类行的最小赋值为 $`p_xp_z`$，第二类为 $`p_x+p_y`$，其余为零，这里二的赋值是一。

用[两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，距离一，$`t=2^{-\lambda}`$，每块对 $`\exp P_{\lambda,2}`$ 的贡献为

```math
 2(1-(1-t)p_xp_z)+4(1-(1-t)p_x)(1-(1-t)p_y)+24.
```

尺度一给出

```math
 \boxed{\exp P_{1,2}(Y)=30B-2A+D.} \qquad (1)
```

只有一元边际 $`A`$ 需要补回。它可以直接由单端素数权求和。

## 3. 实处消掉全部一元项

在任一嵌入下仍用原字母表示像。逐行算平方范数，单块总和恰为

```math
 104+16(\Re\alpha\,\Re\beta-\Re(\alpha\gamma)).
```

其中第二类给 $`16(1+\Re\alpha)(1+\Re\beta)`$，第三类给 $`24-16\Re(\alpha\gamma)`$。其他四类留下常数并消去一元项。这个等式在取平均之前成立。

展开 $`\Re\alpha\,\Re\beta`$ 只用两个符号的相位 $`T(x)/x\pm T(y)/y`$。负号同样满足 [726 第 1 至 3 节](726-height-turquoisejay.md) 的最高幂条件。另一项用和数 $`n+s`$。用权 $`w/N`$，对每一步、每个相位同时应用 726，得同一短素数指数给出的嵌入 $`\sigma`$ 满足

```math
 \frac{\|\sigma Y\|_{\rm F}^2-104B}{16R}
 =\frac DR+O(N^{1/2+o(1)}).
```

更强地，记 $`Z=\|\sigma Y\|_{\rm F}^2`$，此时改在全体嵌入上均匀取平均。由 726 的一阶均值和二阶矩，后者对各步用平方平均不等式，

```math
 |\mathbb E Z-104B-16D|\le R N^{o(1)},\qquad
 \mathbb E(Z-104B-16D)^2\le R^2 N^{1+o(1)}.
```

由于 $`B\asymp RNH^2`$，且 $`Z`$ 和 $`104B+16D`$ 都介于 $`72B`$ 和 $`136B`$ 之间，对数的二阶导数绝对值为 $`O(B^{-2})`$。展开再取指数可得

```math
 \boxed{\frac{\exp(2h_\infty(Y))-104B}{16R}
 =\frac DR+O(N^{o(1)}).} \qquad (2)
```

## 4. 所需方向与比较的余量

把 (1) 或 (2) 读出的 $`D/R`$ 记为 $`F`$。在移位项把 $`\log y`$ 换为 $`\log z`$，代价至多 $`O(H^2|s|)`$，因为单调对数的平移绝对差求和至多 $`|s|H`$。逐步补端点和高次幂共花 $`O(\sqrt N H^3)`$，权取整花 $`O(1)`$，均指归一后。按 [712 式 (2)](712-height-magpiejay.md)，

```math
 \frac{M_n-F}{n}=-J(n)/n+o(1).
```

**待证的是 $`F\ge M_n-n/2304`$。** 两个读数同向，直接套同时比较只有 $`\log(30B)-P_{1,2}(Y)\le h_\infty(Y)`$。左边至多 $`\log(30/25)`$，右边至少 $`\frac12\log(72B)`$。即使扣去 $`\frac12\log(30B)`$，右边仍比这个左边上界大。下一步不改行空间，考察各行的本原向量在全嵌入下是否允许更小的高度代价。

Lean 核共轭、平方范数、局部多项式和预算等。实验核八种素性组合，在 36 个偶数的 4,904 个三元组逐行计算平方范数。取 [727](727-height-greenmagpie.md) 的小样本指数 1667，归一实处与局部读数最大差约 76.92，未达到固定预算。
