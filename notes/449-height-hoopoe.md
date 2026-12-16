# 449 · 反射表的 Cauchy 矩阵与每层剩余类的平方差

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightHoopoe.lean)

[448 式 (2)](448-height-lapwing.md) 需要反射表的秩。下面把表提升为有理数上满秩的矩阵，计算每个子式的二进赋值和距离一处的整个局部值。不同于 [275 第 3 节](275-axis-error.md) 的相邻区间例子，分母在相等标签上也有定义。

## 1. 子式

取两个大小为 $`d`$ 的整数集 $`X,Y`$，取整数 $`a\ge1`$ 使全部标签的直径小于 $`t=2^a`$。记

```math
 K_a(x,y)=\frac t{t+x-y},\qquad x\in X,\quad y\in Y.
```

在二进整数环中，若 $`x=y`$ 则元素为一，否则赋值为 $`a-v_2(x-y)>0`$。因此模二的秩为 $`c=|X\cap Y|`$。取 $`I\subset X,J\subset Y, |I|=|J|=s`$。令 $`u_{lb},v_{lb}`$ 分别为这两个子集模 $`2^l`$ 的剩余类 $`b`$ 中的元素数，则

```math
 \boxed{v_2(\det K_a[I,J])=\frac12\sum_{l=1}^a
    \sum_{b\bmod 2^l}(u_{lb}-v_{lb})^2.} \qquad (1)
```

确实，子式绝对值为

```math
 t^s\frac{\prod_{x< x'}|x'-x|\prod_{y< y'}|y'-y|}
 {\prod_{x,y}(t+x-y)} ,
```

乘积均取所选行列。可用左上角消元归纳，因为消元后的元素等于原元素乘仅依赖行和仅依赖列的两个差商，分子分别为到主元行、列标签的差，分母为该行在主元列、该列在主元行的原分母。故子式全非零。每个不同标签差的赋值等于两者同余的层数，交叉分母在两标签相同时贡献全部 $`a`$ 层。因此每层贡献

```math
 s+\sum_b\left(\binom{u_{lb}}2+\binom{v_{lb}}2-u_{lb}v_{lb}\right)
 =\frac12\sum_b(u_{lb}-v_{lb})^2 .
```

最小的 $`s`$ 个 Smith 指数之和恰为 (1) 在所有该阶子式中的最小值，因为二进整可逆行列变换保持子式生成的理想。

## 2. 全部正指数随深度平移

设 $`z\in X\cap Y`$，用位置 $`(z,z)`$ 的一作主元，消去该行列后有

```math
 K_a(x,y)-K_a(x,z)K_a(z,y)
 =\frac{x-z}{t+x-z}K_a(x,y)\frac{z-y}{t+z-y}.
```

两侧乘子都是二进单位。逐次消去交集后，原矩阵在二进处整等价于 $`c`$ 阶单位阵与剩余两不交集合的同型矩阵之直和。对不交集合，将深度从 $`a`$ 增至 $`a+1`$，任何 $`s`$ 阶子式在 (1) 的新层贡献恰为 $`s`$。相邻阶相减，**每个正 Smith 指数加一**，零指数不动。特别地

```math
 v_2(\det K_{a+1})-v_2(\det K_a)=d-c .
```

## 3. 两个局部值

在距离一处，令 $`L_a`$ 是尺度 $`\lambda>0`$ 的局部值的指数。各分母约分后为奇数，可乘奇公分母得到整矩阵而不改二进局部值。按 [12 月 14 日稿两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，若 $`z=2^{-\lambda}`$，则 $`L_a=\sum_i z^{e_i(a)}`$，其中 $`e_i`$ 为 Smith 指数。于是

```math
 \boxed{c=(L_{a+1}-zL_a)/(1-z).} \qquad (2)
```

取 $`X=S=P_n,Y=v-S`$，对 $`v=n,n+\delta`$ 共同选 $`2^a>3n`$。用 $`c_v`$ 记 (2) 给出的数。由 448 式 (2)，对每个充分大偶数，尚需下列充分条件

```math
 \boxed{N c_n-\sum_{\delta\in V}c_{n+\delta}\ge A/H.} \qquad (3)
```

两种深度确实能消去所有正指数，但右边要比较的仍是相同标签出现的次数。这里的满秩也没有给出 [12 月 11 日稿秩下界](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L519) 所需的小误差。例如若两组标签不交，所有元素都被二整除，而同样阶数的单位阵减去任何这样的二进整矩阵仍模二满秩。仅凭有理数上的秩无法推断单位阵的实范数逼近。

下一步改变标签排列，使最后两层的同余只包括相同位置及选定的二幂移位。检查指数一的重数能否给出移位量，并计算与中心同时出现时的损失。

Lean 核验分层平方差、消元恒等式、奇单位和由平移提取秩等有限步骤。行列式归纳、Smith 理论和到原题的归约为纸面结果。
