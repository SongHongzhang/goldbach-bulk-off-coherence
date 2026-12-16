# 284 · 在短平方周期上合并奇频

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisOdd.lean)

采用 [283](283-axis-ann.md) 的 $`E,F,K,Y,y_d,B,H,h`$ 和 [137](137-short-grid.md) 的 Dirichlet GRH 输入。只需对数长度的平方周期。每个位置同时读一组素数频率。**频率之间无需独立。**

## 1. 先折叠二次幂

令 $`Q=2^s-1`$，$`a`$ 在模 $`Q`$ 的完整剩余系上均匀，$`\langle f\rangle_t=s^{-1}\sum_{j=0}^{s-1}f(2^jt)`$。记 $`e(t)=\exp(2\pi i t)`$。对带符号的奇数 $`u`$ 写

```math
 b_u=\sum_{v\ge0} y_{2^vu}.
```

只有 $`|u|\le 2B`$ 需考虑。整圈平移不改均值，故每个整数 $`r`$ 都有

```math
 \langle Y(r\,\cdot)\rangle_{a/Q}
 =y_0+\sum_{u\ \mathrm{odd}} b_u\langle e(ru\,\cdot)\rangle_{a/Q}.
```

由 [283 第 3 节](283-axis-ann.md) 的整除平方和及欧氏范数的三角不等式，

```math
 \left(\sum_u b_u^2\right)^{1/2}
 \ll H^{3/2}B^{1/4}\sum_{v\ge0}2^{-v/4}
 \ll H^{3/2}B^{1/4}. \qquad (1)
```

## 2. 整圈的精确方差

取正整数 $`T`$，$`2^{s/2}>8BT`$。给任意一组不超过 $`T`$ 的正奇数权重 $`w_r`$，使 $`\sum_r w_r=1`$。定义

```math
 Z(a)=\sum_r w_r\langle Y(r\,\cdot)\rangle_{a/Q},
 \qquad c_k=\sum_{ru=k} w_r b_u .
```

合并后的非零指标 $`k`$ 全是奇数，且 $`|k|\le 2BT`$。于是

```math
 \boxed{\mathbb E Z=y_0,\qquad
 \mathbb E|Z-y_0|^2=\frac1s\sum_k |c_k|^2.} \qquad (2)
```

均值由网格正交给出。方差展开后，因 2 在模 $`Q`$ 下可逆且 $`2^s\equiv1`$，交换两项并沿整圈平移，可将存活条件写为

```math
 2^j k\equiv k'\pmod Q,\qquad 0\le j\le s/2.
```

差的绝对值至多 $`2BT(2^{s/2}+1)< Q`$，只能相等。按奇偶性得 $`j=0`$ 和 $`k=k'`$。每个频率只留下 $`s`$ 项。这里不要求所选相位恰有周期 $`s`$，也不要求 $`r`$ 与 $`Q`$ 互素。

## 3. 用大素因子限制重数

取 $`T=\lceil\sqrt B H^3h^2\rceil`$，令 $`s`$ 为符合上界条件的最小正整数。取 $`(T/2,T]`$ 中的全部素数，记其个数为 $`M`$，各权 $`1/M`$。对充分大的 $`n`$，有 $`(T/2)^3>2BT`$。每个非零 $`k`$ 至多被两个候选素数整除。用 Cauchy 合并，再把各纤维的平方和相加得

```math
 \sum_k|c_k|^2\le\frac{2}{M^2}\sum_r\sum_u b_u^2,
 \qquad
 \boxed{\mathbb E|Z-y_0|^2\ll\frac{H^3\sqrt B}{sM}\ll h^{-2}.}
 \qquad (3)
```

最后用素数定理和 $`s\asymp\log T\asymp H`$。素数筛选改了 [283 式 (2)](283-axis-ann.md) 的原权，只保留常数项。此处没有对整个高半段的原权作同样断言。

## 4. 符号条件

因此对某两个固定正数 $`\eta,c`$，若逐大偶数都有

```math
 \Pr_a\{\Delta(n)+\Re Z(a)\ge -1/1152+\eta\}\ge c, \qquad (4)
```

则由 (3)，误差小于 $`\eta/2`$ 的相位必与该事件相交，再用 [283 式 (1)](283-axis-ann.md) 即可。下一步尝试用单端素数和直接计算这一统计量，保留实部平方与虚部平方之差。

[AxisOdd.lean](../lean/AxisOdd.lean) 严格核验五条有限声明，限标准三公理子集，涵盖大素因子数、同余还原、奇性、纤维平方和及归一化。整圈正交、(1) 的均方输入与总体归约为纸面证明。(4) 和原题未证。
