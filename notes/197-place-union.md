# 197 · 用两色外幂合并多个素数处的整除记录

2026-12-16 · [题面](../README.md) · [矩阵起点](183-local-smith.md) · [Lean](../lean/PlaceUnion.lean)

[183](183-local-smith.md) 先找到真实配对，再把它写进矩阵。这里每一列只查一个素数处的整除性，在同一空间中保留这些检验落在哪个坐标上。外幂将重复记录只计一次。给列乘上相应的素数后，还能读出删除单个检验的影响。

## 1. 同一批列，两次放置

写 $`H=\log n,\ h=\log H,\ X=n/H^5`$，令 $`S=[2X,n-2X]\cap\mathbb P`$，$`v=n\pm2^j`$ 取题面移位。对 $`p\in S`$ 定义

```math
 A_p=\{\ell\in\mathbb P:\ell^2\le n,\ \ell\mid n-p\},\qquad
 B_p=\{\ell\in\mathbb P:\ell^2\le n,\ \ell\mid v-p\}.
```

两集合不交，因为公共素数整除二次幂，而两数均为奇数。两数都介于 $`X`$ 和 $`n`$ 之间，所以各自的集合为空当且仅当该数为素数。

用 [OpenAI 12 月 11 日稿的外幂构造](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7418-L7478)，所有分数设为零。对每个坐标 $`p`$，在直线上放以下列，所有坐标共用向量空间 $`\mathbb Q^S`$。

* 在 0 放一个 $`e_p`$。
* 每个 $`\ell\in A_p`$ 在 $`x`$ 放一列 $`e_p`$。
* 每个 $`\ell\in B_p`$ 在 $`y`$ 放一列 $`e_p`$。

取 $`(x,y)=(1,2)`$ 或 $`(2,1)`$。颜色为 1、2。每列选一个颜色子集，张量系数是所有选中的带色列 $`e_p\otimes e_i`$ 组成的方阵的行列式，大小不合则置零。每列的子集大小固定后得到一个分块。定义 $`M_v(x,y)`$ 为所有非零分块的几何值的最大值，采用自然对数。用 [12 月 14 日稿的三条公理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L181-L198) 即可计算，无需让颜色数趋于无穷。

## 2. 有限颜色的精确值

令 $`a_p,b_p`$ 分别为 $`A_p,B_p`$ 非空的指示量。则

```math
 M_v(x,y)=(\log 2)\sum_{p\in S}\max(xa_p,yb_p).\qquad (1)
```

按坐标排列各列，任一非零分块在每个坐标的总次数必为 2。行列式按坐标分解，重排的符号在固定分块中是常数。每个坐标仅有两种情形。

* 一列占两色，局部因子为单位标量。
* 两列各占一色，局部因子为二阶反对称矩阵。作整可逆换基得到单位矩阵。两列在同一点时值为零，在不同点时值为距离乘 $`\log 2`$，见[共享指标的取值](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L280-L297)。

乘积的值相加，各坐标可分别选最远的两列。从 0 到最远点的距离正是 (1) 中的最大值。相同证明对任一局部泛函也成立，甚至对每个非零分块都没有高度损失。故直接用未加权张量的总损失仍不能定出方向。

令 $`r_w=\#\{p\in S:w-p\in\mathbb P\}`$。交换两个位置，得到

```math
 \frac{M_v(1,2)-M_v(2,1)}{\log 2}
 =\sum_p (b_p-a_p)=r_n-r_v.\qquad (2)
```

两端都是合数的行严格抵消，即使两边的因子个数完全不同。令 $`J(n)`$ 表示题面左边的实积分，$`A_n`$ 表示对移位的平均，$`b_n`$ 沿用 [183 第 3 节](183-local-smith.md) 的主弧差。则

```math
 \frac{J(n)}n=\frac{H^2}{n\log2}\, A_n\big[M_v(1,2)-M_v(2,1)\big]-b_n+o(1).
 \qquad (3)
```

确实，相较于 183，端点至多改变 $`O(X+\sqrt n)`$ 个位置，每项代价 $`O(H^2/n)`$。其余去权误差仍为 $`O(h^2/H)`$。式 (3) 需要第一项逐偶数至少为 $`b_n-1/1152+\eta`$，其中 $`\eta>0`$ 固定。

## 3. 把单个素数处的损失变为可计算的删除量

将每个有素数标记的列换为 $`\ell e_p`$，保留 0 处的单位列。几何值不变。在有限处 $`q`$ 取 [12 月 14 日稿同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L239) 的尺度 $`\lambda=2`$。记 $`M_{v,q}`$ 为各分块局部值的最大值。**这里在每个有限处重新取最大值，不能把它当成同一个固定分块。**

选用一列 $`q e_p`$ 一次损失 $`2\log q\ge 2\log2`$，已不小于任一距离收益。总可改用 0 处的列独占两色。其余素数列都乘了局部单位。因此 $`M_{v,q}`$ 正是从 (1) 删除标记 $`q`$ 后的最大值。

写 $`D_v=M_v(1,2)-M_v(2,1)`$，$`D_{v,q}`$ 同理。则

```math
 \frac{D_v-D_{v,q}}{\log2}=
 \#\{p:B_p=\{q\}\}-\#\{p:A_p=\{q\}\}.\qquad (4)
```

只有某一侧的全部记录只涉及这个素数时，它才改变符号差。取更大的尺度，结果也相同。若给标记集合 $`E`$ 中的列都乘同一个素数 $`q`$，其余列不乘，(4) 中的条件改为对应集合非空且包含于 $`E`$。

只相加 (4) 仍漏掉至少两个不同小素因子的行。下一步检验能否用一次局部秩计算同时处理这些行，避免逐处相加。式 (2) 的合并和式 (4) 的局部解释均未给出所需的逐点不等式。

[PlaceUnion.lean](../lean/PlaceUnion.lean) 按 [009](009-marks.md) 的环境严格通过 9 条声明，仅用标准三公理，覆盖最小素因子、两侧不交、位置交换及求和、两色计数、线段直径与误差传递。外幂分块的张量解释、文献中的泛函存在性和解析归约均未在本题形式化。原题未证。
