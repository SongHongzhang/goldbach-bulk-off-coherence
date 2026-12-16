# 354 · 只拆方阵的一侧，任意多点仍有行列式界

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightStar.lean)

[353](353-height-circuit.md) 的方阵有一个统一的行列式上界，直接用两点总高度不足以判别方向。下面证明，把行号任意分解成多个指标，放到平面上的任意位置，只要列号仍可在一点整体换基，同一限制仍然成立。

## 1. 结论

取任意非奇异整数矩阵 $`Y`$，阶数 $`R=\prod_{i=1}^s d_i`$。把行号按任一双射重排为元组 $`a=(a_1,\ldots,a_s)`$，其中 $`0\le a_i< d_i`$。第 $`i`$ 个指标放在点 $`z_i`$，整个列指标放在 $`z_0`$。允许点重合。记所得张量为 $`T`$。用 [12 月 14 日稿的泛函公理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L135-L239) 及[共享指标和求和界](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L277-L305)。对几何值 $`H`$ 和任一素数 $`p`$ 处尺度 $`\lambda>0`$ 的局部值 $`P_\lambda`$，有

```math
 \boxed{\begin{aligned}
 H(T)&=\sum_i |z_i-z_0|\log d_i,\\ H(T)-P_\lambda(T)&\le
 \frac{\lambda}R v_p(\det Y)\log p .
 \end{aligned}} \qquad (1)
```

记同样拆行的单位阵为 $`E`$。在 $`z_0`$ 重排列基，$`E`$ 就是各对 $`z_0,z_i`$ 间共享指标的乘积，故在几何和局部两种泛函上都取第一行的值。在几何处所有非奇异列变换都可逆，$`H(T)=H(E)`$。

## 2. 一侧三角化与词频

给行元组按混合进制编号

```math
 \nu(a)=a_1+d_1a_2+\cdots+d_1\cdots d_{s-1}a_s.
```

按此顺序处理各行，无须对拆开的行做联合操作。在第一行用列变换把一个赋值最小的非零元移到首列，消去该行其余项。依次在剩余列中重复，得到下三角阵，记主元为 $`u_0,\ldots,u_{R-1}`$。这些列操作及其逆在该处都整。尤其

```math
 \sum_j v_p(u_j)=v_p(\det Y).
```

取 $`N`$ 次张量积，令 $`R\mid N`$。在整列一侧只留每个编号各出现 $`N/R`$ 次的词。在第 $`i`$ 个行指标上，只留各字母出现 $`N/d_i`$ 次的词。每个限制都在自己的点上完成。

在留下的非零项中，每位的行编号至少是列编号。因 $`\nu`$ 是各个行指标的线性组合，行编号的总和已被各自的词频固定，与列编号总和相同。因此每位都相同。反过来，符合整列词频的对角项都在。系数全是

```math
 c_N=\left(\prod_{j=0}^{R-1}u_j\right)^{N/R}.
```

这一步沿用 [266](266-axis-flag.md) 的逐位强制，但不要求共线。还要核对只留联合词频后，能否恢复所有独立指标的几何值。

## 3. 用多项式个副本覆盖全部词

令 $`A`$ 为列侧留下的词集，$`E_A`$ 为 $`E^{\otimes N}`$ 限于这些对角项的张量。均匀词频在多项式展开中项数最多，因为将出现次数相差至少 2 的两个字母调平会增加词数。总词频类型至多 $`(N+1)^R`$，故

```math
 |A|/R^N \ge (N+1)^{-R}.
```

对每个位置和每个行指标分别作循环平移，列侧作完全相同的元组平移。此操作在每个点上都是允许的置换。取独立均匀平移，任一固定词落入平移后集合的概率为 $`|A|/R^N`$。取

```math
 K=\left\lceil (N\log R+1)(N+1)^R\right\rceil
```

次，未覆盖词的期望至多 $`R^N\exp(-K|A|/R^N)<1`$。故有一组覆盖。把每个词分配给第一个覆盖它的副本；只在集中列侧删去不归本副本的词，求和即得整个 $`E^{\otimes N}`$。

固定原来的矩阵与点集 $`S`$。用普通和界与局部整映射单调性，

```math
 \begin{aligned}
 N H(E)&\le P_\lambda(E_A)+W(S)\log K,\\ P_\lambda(E_A)-\lambda (N/R)v_p(\det Y)\log p
 &\le N P_\lambda(T).
 \end{aligned}
```

先对固定 $`R`$ 令 $`N`$ 沿其倍数趋于无穷，$`\log K=o(N)`$，得到 (1)。这个极限不需要对增长的 $`R`$ 一致。

## 4. 对上一轮的含义

逐处相加，

```math
 \sum_p \mathbb E[H(T)-P_\lambda(T)]
 \le \frac{\lambda}R\log|\det Y|
 \le \lambda\left(\log\|Y\|_{\mathrm F}-\tfrac12\log R\right).
```

拆行不改 Frobenius 范数。对 353 的矩阵与基准，行列式绝对值相同，因而直接代入总高度上界仍不能判别周期位置。这也适用于拆列而保持整行的情形。并未断言实际局部值都相同。

若两侧同时拆开，第一步的联合列变换和最后的逐词删取都未必允许。下一步检验两侧各两个指标时，哪些受限的消元仍能实现，尤其要分清不同划分之间的张量秩与固定划分下的行列式。

[HeightStar.lean](../lean/HeightStar.lean) 严格核验八条有限声明，含总和迫使逐项相等、编号、按词频取积的整数版本和余量消去。完整张量、覆盖和渐近论证为纸面证明。原题未证。
