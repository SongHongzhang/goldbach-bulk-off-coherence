# 699 · 任意多个尺度插值，只对正项套高度界仍超支

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightAzureJay.lean)

用 [698](698-height-variedtit.md) 的同一矩阵 $`M_n`$。记 $`t=Hs>0`$，$`k(t)=1-e^{-t}`$。允许任意有限个尺度、任意实系数，要求对大小恰为 $`X,X^2`$ 的两个单项分别还原正负号，即

```math
 \sum_j w_j k(t_j)=1,\qquad \sum_j w_j k(2t_j)=-1 . \qquad (1)
```

698 是一个例子。研究把 $`c_n r\sum_j w_j G(t_j/H)`$ 中的负项原样保留，**只把正项**用同时比较上界替代的代价。每个正项可另选与原阵整幺模等价的矩阵 $`B_j`$，取

```math
 E=c_n\sum_{w_j>0} w_j\left(\frac{rt_j}H\log\|B_j\|_{\rm F}-rG(t_j/H)\right).
```

令 $`N_b`$ 为 691 两栏所有真命中中标号 $`b=1,2`$ 的行数（分别对应正、负）。定义

```math
 A=\frac{r\log r}{2H},\quad
 F(t)=At+\sum_{b=1,2}N_b(bt-k(bt)),\qquad
 K=\min_{t>0}\frac{F(t)}{k(t)^2}.
```

**纸面结论。** 以趋一概率，所有中心、全部选择同时满足

```math
 \boxed{E\ge (3-o(1))c_n K,\qquad c_n K\asymp HhV\longrightarrow\infty .} \qquad (2)
```

这对确实能以小误差还原有向和的插值也成立。仅有 (1) 时并不保证插值本身准确。

## 1. 不能消掉的两笔差

令 $`\Delta`$ 为非零满秩子式的正最大公因数。由 Cauchy–Binet 和算术几何平均，任意等价矩阵都有

```math
 r\log\|B_j\|_{\rm F}\ge \frac r2\log r+\log\Delta .
```

乘积奇异值是所有满秩子式平方和的平方根，故至少为 $`\Delta`$。另一方面，每处由指数函数凸性，平均指数的负对数不超过负指数的平均（即 $`-\log\mathbb E e^{-sZ}\le s\mathbb E Z`$），从而 $`rG(s)\le s\log\Delta`$。因此高度替代至少多出 $`At`$。

为精算第二笔差，令 $`M=ThV/H`$。由 698 第 2 节 $`r\asymp TV,\ A\asymp M,\ N_1+N_2\ll M`$。一致地有

```math
 \frac{\log\Delta}H=\sum_b bN_b+o(M),\qquad
 rG(t/H)=\sum_b N_b k(bt)+o(M)t. \qquad (3)
```

实际每个非平凡行内容的对数至多 $`3H`$，在真命中且非短端时为 $`bH+O(h)`$。短端与坏行共 $`O(H)`$ 个。由独立列，$`\Delta`$ 是行内容之积。对第二式先用 698 的 $`L_p`$，真命中由 $`k`$ 的 Lipschitz 界处理，坏行的全部损失由 $`k(x)\le x`$ 控制为每行至多 $`3t`$。回到对数的余项至多

```math
 O\left(\frac{\max_p L_p(t/H)}r\sum_p L_p(t/H)\right)
 \ll (M/r)Mt=o(M)t .
```

最大值至多非平凡行数，而总和可用对数之和估计。因此余项系数与尺度无关，包括趋零和趋无穷的尺度。合并得每个括号至少为 $`F(t)-o(M)t\ge(1-o(1))F(t)`$。

## 2. 允许重选全部尺度

$`k(2t)=2k(t)-k(t)^2`$，故 (1) 强制

```math
 \sum_{w_j>0}w_j k(t_j)^2\ge\sum_j w_j k(t_j)^2=3 .
```

直接得到 (2)。因 $`At\le F(t)\ll At`$，$`t/k(t)^2`$ 在两端都趋无穷，极小点位于某个固定紧区间内，且 $`K\asymp A`$。

单看最后的系数约束，固定极小点 $`t`$，令 $`y=k(t), z=k(\epsilon)`$，$`0< \epsilon< t`$。在 $`t,\epsilon`$ 分别取权

```math
 \frac{3-z}{y(y-z)},\qquad -\frac{3-y}{z(y-z)}
```

恰满足 (1)，正权乘 $`F(t)`$ 趋于 $`3K`$。能否达到 (2) 的首项还取决于整矩阵能否接近奇异值下界。下一步把非单位 Smith 因子拆成小系数块，检查可用单位行的数目及小尺度的负权误差。

Lean 核核函数恒等、正权约束代数、双尺度系数与高度余量。行列式、局部值和一致误差为纸面。
