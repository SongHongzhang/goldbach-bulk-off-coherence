# 698 · 同一个矩阵在两个尺度的总损失给出有向读数

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightVariedTit.lean)

在 [697](697-height-groundtit.md) 的矩阵中只作一个调整。写 $`X=2^m`$，粗数栏的 $`2^{bR(y)}`$ 换成 $`X^{bR(y)}`$。仍记矩阵为 $`M_n`$，秩为 $`r`$。在距离一的两点上取

```math
 G(s)=\sum_p(\log r-P_{s,p}(M_n)),\qquad s_0=1/m,\qquad c_n=\frac{H_0^2X}{nT}.
```

这里求和遍及所有素数，不需要逐个指定系数。**纸面结论。** 以趋一概率逐中心一致地有

```math
 \boxed{c_n r\left(\frac{40}3G(2s_0)-18G(s_0)\right)-8\lambda du
 =-J(n)/n-1/2304+o(1).} \qquad (1)
```

两个尺度共用同一矩阵。局部值是 [12 月 14 日稿同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L213-L265) 中的值，按两点公式与局部泛函的选择无关。给左边逐中心上界 $`1/4608`$ 足够。

## 1. 统一两个尺度

先把 $`rG(s)`$ 换成 $`\sum_p L_p(s)`$，其中 $`L_p(s)=r-\exp P_{s,p}(M_n)`$。每行在每个素数处独立贡献

```math
 f(t)=-18(1-t)+\frac{40}3(1-t^2),\qquad t=p^{-s_0 v_p(d_i^b)} ,
```

这里 $`d_i^b`$ 是该行两坐标的公因数。$`f(1)=0`$，且 $`f(1/2)=1,\ f(1/4)=-1`$。后两个条件唯一决定两个系数。粗数栏完全精确。对素数栏的真长素数 $`y\ge X/H^{10}`$，$`t=y^{-b/m}=2^{-b}+O(h/H)`$，而 $`f`$ 在单位区间上 Lipschitz 常数至多十八。[692](692-height-coaltit.md) 给每中心真命中数 $`O(ThV/H)`$，归一误差至多 $`O(h^2V)=o(1)`$。

短端每中心命中均值至多 $`T/H^{10}`$，由子集计数界对全部中心同时至多 $`O(H)`$ 行。697 第 1 节的坏行至多 $`O(H/\log z)`$ 条，每行至多涉及 $`O(H/\log z)`$ 个不同奇素数。故这两部分归一费用为

```math
 O\left(c_n(H+H^2/(\log z)^2)\right)=o(1).
```

于是即使把所有奇素数都加进来，也只给 [691](691-height-azuretit.md) 的读数带来小误差。

## 2. 从指数值回到损失本身

在 691、692 的共同好事件上 $`r\asymp TV`$。上界已知，下界可将 692 的正命中数对全部中心求和，至少 $`\gg XTV/H`$，每行由素数上界至多出现 $`O(X/H)`$ 次。两栏全部真实命中数至多 $`O(ThV/H)`$，粗数栏这里直接用 691 第 1 节的均值和 Bernstein 取并。因此加上坏行后，对两个尺度均有

```math
 \sum_p L_p(s)\ll ThV/H,\qquad \max_p L_p(s)/r\ll h/H .
```

逐处用 $`-\log(1-x)=x+O(x^2)`$，得到

```math
 0\le c_n\left(rG(s)-\sum_p L_p(s)\right)
 \ll \frac{c_n}r\left(\sum_p L_p(s)\right)^2\ll h^2V=o(1).
```

代回完成 (1)。这步没有把两个尺度的不等式相减。下一步查清即使负系数处保留真实损失，仅在正项用同时比较上界，是否仍会超出固定余量，以及换尺度或整换基能否修复。

Lean 核系数、插值、Lipschitz 界与唯一性。局部值、概率与归约为纸面。
