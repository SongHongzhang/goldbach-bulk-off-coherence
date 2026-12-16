# 498 · 非负权逐轴旋转也不能降低共同旋转的门槛

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightWaxwing.lean)

在 [497](497-height-oystercatcher.md) 的同一好对上，改取 $`l`$ 个向量 $`u_i=(u_{ip})_{p\in I}`$，每个坐标模长为一。令

```math
 LF(z)=\sum_i w_i F((u_{ip}z_p)_{p\in I}),\qquad
 w_i\ge0,\quad\sum_i w_i=1.
```

允许不同轴在相同节点处作不同旋转。记 $`A=h`$ 或 $`\eta h`$，分别用于单表和两表差。对 $`1\le l\le20h`$ 仍有

```math
 \boxed{\inf_L E_\pm\asymp A\lambda^l/l! .} \qquad (1)
```

$`E_\pm`$ 为实误差在两个方向各自的上确界。上界已有等距共同旋转。下界只用一个依赖节点的圆周上的测试。

## 1. 将向量压到圆盘

取 $`w_b\ge1/l`$，令 $`z_p=w\overline{u_{bp}},\ |w|=1`$。写

```math
 \rho_i=\sum_{p\in I}\frac{2}{p\lambda}u_{ip}\overline{u_{bp}},
 \quad M_j=\sum_i w_i\rho_i^j .
```

则 $`|\rho_i|\le1`$ 且 $`\rho_b=1`$。用 497 第 1 节的逐阶近似，$`LF(z)`$ 对 $`w`$ 的 $`j`$ 次系数等于

```math
 \frac{\lambda^j}{j!}\left(a M_j+O(H^{-3/5})\right),\qquad a\asymp A.
```

此处利用权非负、总和一。沿这个圆周，实误差的均值为零。由 497 的单侧 Fourier 界，两个方向各有

```math
 |M_j|\ll (E_\pm/A)\,j!/\lambda^j+H^{-3/5}/A,\qquad 1\le j\le l. \qquad (2)
```

## 2. 保留三角权的斜率

在闭单位圆盘上取

```math
 K(u)=l+1+2\Re\sum_{j=1}^l(l+1-j)u^j .
```

边界上它是 $`|1+u+\cdots+u^l|^2`$，由调和最小值原理在整个圆盘非负。故

```math
 2\sum_{j=1}^l(l+1-j)|M_j|
 \ge \sum_i w_i K(\rho_i)-(l+1)
 \ge (l+1)^2/l-(l+1)\ge1 .
```

若把三角权全部放大到 $`l`$，会无端损失一个因子。令 $`r=l-j`$，由 $`j!r!\le l!`$，

```math
 \sum_{j=1}^l(l+1-j)\frac{j!}{\lambda^j}
 \le\frac{l!}{\lambda^l}\sum_{r\ge0}\frac{(r+1)\lambda^r}{r!}
 =\frac{l!}{\lambda^l}(1+\lambda)\exp(\lambda).
```

代回 (2)，误差 $`O(l^2 H^{-3/5}/A)=o(1)`$，得到 (1)。对 [495](495-height-noddy.md) 的外部符号评价，非负平均与原多项式的差一致为 $`O(H^{-1})`$，故两侧同样只需加减这一误差。

非负权保证最大节点在核平均中的贡献不会被抵消。对复权尚无这个下界，也不排除依赖起始相位再选节点。下一步用每个向量各有一个消失因子的多元多项式，检查复权及其总变差的代价。

Lean 核验相关界、取大权、非负求和、三角权斜率与余量。圆盘、解析估计和渐近为纸面证明。
