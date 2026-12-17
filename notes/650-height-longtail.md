# 650 · 确定性的五的幂与两份反射，只用单端数据设定方差参照

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightLongtail.lean)

用 [641](641-height-knot.md) 的 $`W=P-R/V`$、[575](575-height-auklet.md) 的 $`B`$，在阶 $`d=8X`$ 的循环群上补零。记 $`\mathcal S`$ 为全部题定正负幂移位，$`\ell=|\mathcal S|`$。定义

```math
 H_0=\log(4X),\quad L=\lceil H^5\rceil,\quad m=\lceil H^{18}\rceil,\quad
 t_n=\mathfrak S(n)-a_0(n)+1/2304.
```

用方括号表示取最近整数，恰好一半时向上取。置

```math
 b_x=[LB(x)/H_0],\qquad w_y=[LW(y)/H_0],\qquad
 u=[Ln t_n/(4dH_0^2)].
```

这里不用例外修正，也没有随机选择。

## 1. 每个位置用四个指数

对每个 $`(x,s)\in(\mathbb Z/d\mathbb Z)\times\mathcal S`$，按下表取数，再将**每项**加 $`4L`$。以五为底、所得数为指数，分别形成对角阵 $`M,D`$，阶数 $`N=4d\ell`$。

```math
 \begin{array}{c|cccc}
 M&b_x+w_{n+s-x}&b_x-w_{n-x}&L+u&-L-u\\ D&b_x+w_x&b_x-w_x&L-u&-L+u
 \end{array}
```

指数均为非负整数，因为 $`0\le b_x\le L`$，$`|w_y|\le L`$，$`u=o(L)`$。参照用同一个下标只为方便，任意重排参照的 $`w`$ 列并在正负两项中同步使用，都不改变其均值及方差。

记 $`\sigma_M,\sigma_D`$ 为指数的总体标准差。**纸面定理。** 两阵行列式相同。在 [646](646-height-mallard.md) 的固定对角上三角费用下，逐中心一致地有

```math
 \boxed{\frac{4dH_0^2\sigma_D\sqrt{2\pi}}{n L^2}
 \frac{C(M^{\otimes m},D^{\otimes m})}{N^m\sqrt m\log5}
 =\left(-J(n)/n-1/2304\right)_++o(1).} \qquad (1)
```

整个左边的比例因子不需要实际反射的配对数。逐中心给左边以 $`1/4608`$ 的上界就足够。幂次虽有限，矩阵阶数很大。

## 2. 两个单端平方精确消去

固定 $`s`$，两个反射都是置换，故 $`w`$ 的两份和相同，行列式相等。均值相同也使共同平移 $`4L`$ 不影响方差差。平方展开后 $`b_x^2`$ 逐项消去，两个反射的 $`w^2`$ 沿 $`x`$ 求和后恰与参照相消。预算位置的差为 $`8Lu`$。所以

```math
 \sigma_M^2-\sigma_D^2=
 \frac{1}{2d}\mathbb A_s\sum_x b_x(w_{n+s-x}-w_{n-x})+2Lu .
```

每个乘积取整只花 $`O(L)`$，预算舍入同阶。循环卷积在实际和数上无折返。用 [642 第 1 节](642-height-courser.md) 取整前的方向式，即 $`\sum_p(\log p)d_p^W=\mathbb A_s(B*W)(n+s)-(B*W)(n)`$，得

```math
 \boxed{\frac{2dH_0^2}{nL^2}(\sigma_M^2-\sigma_D^2)
 =J(n)/n+1/2304+o(1).} \qquad (2)
```

归一化舍入费 $`O(H^2/L)=o(1)`$。若只求 (2)，根本不用形成高阶矩阵。

## 3. 替换未知标准差

两个预算位置保证 $`\sigma_D,\sigma_M\asymp L`$，因为一对相反数关于任意中心的平均平方距离不低于关于零的值。由 575 第 3 节和 [639 式 (3)](639-height-sabrewing.md) 分别估计 $`B*P`$ 和 $`B*R/V`$，两者均为 $`O(XHhV+Xh)=o(XH)`$。故 (2) 右边为 $`o(H)`$，给出 $`|\sigma_D-\sigma_M|=o(L/H)`$。

按 [649](649-height-goldeneye.md) 式 (1)，只有五处有贡献。除去 $`\log5`$ 后，误差为 $`O(Lm^{-1/6})`$。乘上本篇 (1) 的前因子后是 $`O(H^2m^{-1/6})=o(1)`$。最后用

```math
 2\sigma_D(\sigma_D-\sigma_M)_+
 =(\sigma_D^2-\sigma_M^2)_++(\sigma_D-\sigma_M)_+^2 .
```

末项乘 $`2dH_0^2/(nL^2)`$ 为 $`o(1)`$，结合 (2) 即证。

**边界与下一项检验。** 这里消去的是两个单端平方，真实交叉项保留。尚无独立的逐中心费用上界。可尝试以同一张附加对角表替代高张量幂，检验用缓慢变化的指数重数是否也能读出 (2) 的负部，并量化维数和高度。

Lean 核均值、平方差、预算、正部换算和余量。有限实验核了 5,750 组循环数据。筛、积分与张量费用为纸面证明。
