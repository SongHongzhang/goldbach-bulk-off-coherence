# 245 · 用整周期把比较集中到二进的一层

2026-12-16 · [题面](../README.md) · [Lean](../lean/DyadicRead.lean)

[244](244-smith-cut.md) 保持原边框不动时，仍有共同倍数的高度代价。这里先在允许的误差内消去非恒定列。再让偏移取遍一段连续整数。新矩阵满秩，在 2 处恰有相邻两层发生交换，取任一正尺度均可判断同一方向。代价是矩阵阶数随行数增长。

## 1. 哪一项仍含未知量

沿用 [242](242-gram-prune.md) 的行条件，记 $`C_w`$ 为行数，$`c_w=H^2C_w/n`$。用该篇的记号写 $`D_w=W_w^\top W_w`$ 和 $`b_w=W_w^\top\mathbf1`$。则对中心和移位同时有

```math
 c_w=s_wM-R_w+\mathcal E,\qquad
 \frac{H^2}n b_w^\top D_w^{-1}b_w=s_w(M-K)+\mathcal E. \qquad (1)
```

第一式在 [242 第 1 节](242-gram-prune.md) 取两个常数列，再扣掉第一端也是素数的行。第二式把第一式减去 242 式 (1) 的最小平方和。投影项内的素数对贡献严格抵消。于是 [241 式 (4)](241-axis-cap.md) 的左端等于

```math
 \Delta(n)+(M-1)\mathcal D_n s-\mathcal D_n c+\mathcal E .
```

取 $`0<\eta<1/1152`$ 固定，$`N`$ 为移位数，$`B=nN/H^2`$。记 $`\bar s`$ 为移位平均，定义

```math
 \begin{aligned}
 \Delta_*&=\min\{\Delta(n),\,6(s_n+\bar s)\},\\[2pt]
 A&=\left\lfloor B\left(\Delta_*+(M-1)\mathcal D_n s+1/1152-\eta\right)\right\rfloor,\\[2pt]
 Y&=A+\sum_{w\ {\rm shifted}} C_w-N C_n .
 \end{aligned} \qquad (2)
```

逐大偶数有 $`Y\ge0`$ 即足，仍可留出 $`\eta/2`$。上截只减少可用的主弧补偿。由 [202 式 (4)](202-sieve-end.md) 知 $`\Delta\ge-o(1)`$。由 242 的平方和非负知 $`0\le R_w\le (4+o(1))s_w+\mathcal E`$。把 (1) 代回 (2)，$`M`$ 项消失，故

```math
 |Y|\le 12 B(1+s_n+\bar s)
```

对充分大的偶数成立。即使不知 $`Y`$ 也能预选最小的 $`Q=2^m>12 B(1+s_n+\bar s)`$，其中 $`m=O(H)`$。

## 2. 在 2 处只剩一次跳变

令 $`T_\pm`$ 为阶数 $`Q`$ 的对角矩阵，第 $`i`$ 项为 $`Q+i\pm Y`$，$`1\le i\le Q`$。矩阵元素都是正整数，只仿射依赖各个行数。在 [12 月 14 日稿的整数矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 中取两指标间距 1，用 $`V_2`$ 表示局部值的指数，置 $`z=2^{-\lambda}`$。则

```math
 \boxed{V_2(T_-,\lambda)-V_2(T_+,\lambda)
      =\mathrm{sgn}(Y)z^m(1-z).} \qquad (3)
```

只证 $`0< Y< Q`$，另一侧交换两阵即可。用 $`g(t)=z^{v_2(t)}`$。将负号区间向右平移 $`2Y`$，所得和减去原和为

```math
 \sum_{j=1-Y}^{Y}\big(g(2Q+j)-g(Q+j)\big).
```

这是前缀和相减，对 $`2Y>Q`$ 也成立。因 $`|j|< Q`$，所有非零 $`j`$ 的两项赋值都等于 $`v_2(j)`$。唯一留下 $`j=0`$，得到 $`z^{m+1}-z^m`$，取反便是 (3)。对任意赋值的函数也可作同样计算，故确实只把一个 $`m`$ 换为 $`m+1`$。

## 3. 可容许的误差

取 $`z=m/(m+1)`$，即 $`\lambda=\log_2(1+1/m)>0`$。因为 $`(1+1/m)^m\le e`$，逐大偶数只须证明

```math
 V_2(T_-,\lambda)-V_2(T_+,\lambda)
 \ \ge\ -\frac1{2e(m+1)}. \qquad (4)
```

若 $`Y<0`$，(3) 会使左端至多为 $`-1/(e(m+1))`$。这是绝对误差要求。两个值本身可达 $`Q`$ 的量级，普通相对误差估计并不够。

这一步去掉跨素数的比较，却把全部未知信息放在了一个整数中。直接代入 (3) 没有证明 (4)。下一步检验仅仿射依赖这个整数的矩阵能否缩阶，尤其是少量素数处各自同向时的次数限制。

[DyadicRead.lean](../lean/DyadicRead.lean) 严格通过 11 条有限声明，限标准三公理的子集。包括投影相减、截断方向、区间端点、平移求和、单项残差和符号检验。筛估计、赋值代入和渐近合并为纸面推导，(4) 及原题待证。
