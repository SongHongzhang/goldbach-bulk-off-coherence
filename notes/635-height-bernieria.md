# 635 · 用总局部损失的倍增差恢复素数对数权

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightBernieria.lean)

固定 [634](634-height-bristlebird.md) 的整数矩阵 $`M_n`$，把 $`\rho`$ 换成恒等置换得到参照 $`M_n^0`$。两者的实奇异值多重集相同。记 $`q=6d`$，令

```math
 F_M(\lambda)=\sum_p(\log q-\log E_p(M,\lambda)),\qquad
 G_n(\lambda)=q(F_{M_n^0}(\lambda)-F_{M_n}(\lambda)).
```

取距离一，$`E_p`$ 为局部值指数。参照的 $`\Delta_p`$ 处处为零，故 $`F_{M_n^0}`$ 也与 $`n`$ 无关。每次只取各素处损失的总和。

**纸面定理。** 任意 $`l>0`$ 均有

```math
 \boxed{\begin{aligned}
 \sum_{j\in\mathbb Z}\frac{G_n(2^j l)}{2^{j+1}l}
 &=\sum_p(\log p)\Delta_p(n)+O(XH/Y),\\ \frac1{2\log 2}\int_0^\infty G_n(\lambda)\frac{d\lambda}{\lambda^2}
 &=\sum_p(\log p)\Delta_p(n)+O(XH/Y).
 \end{aligned}} \qquad (1)
```

两式绝对收敛。特别地，取 $`l=H^{-5}`$，$`k=\lceil 8\log_2 H\rceil`$，只要 $`k`$ 个正尺度就有

```math
 \boxed{\frac{J(n)}n=\mathfrak S(n)-a_0(n)
 +\frac Hn\sum_{j=0}^{k-1}\frac{G_n(2^j l)}{2^{j+1}l}+o(1).} \qquad (2)
```

## 1. 在零尺度之前先减参照

写 $`w=1-p^{-\lambda}`$。按 634 式 (2)，$`E_p-E_p^0=\Delta_p w^2`$。两指数均在 $`[q-6N_p,q]`$ 中，且 $`N_p\le3X/p`$，$`|\Delta_p|\le N_p`$。由对数中值定理，

```math
 \left|q\log(E_p/E_p^0)-\Delta_p w^2\right|
 \ll (N_p/q)|\Delta_p|w^2.
```

误差保留同一个平方，不能在零附近用常数替换。对固定 $`X`$ 只有有限多个有关素数。每处平方在零附近为 $`O(\lambda^2(\log p)^2)`$，在无穷处有界。若分别积分两份损失，原来的线性项会令零端发散。

## 2. 每一个素数使用相同尺度表

对 $`u=\log p`$ 令 $`f(\lambda)=(1-e^{-\lambda u})/\lambda`$，都有

```math
 \frac{(1-e^{-\lambda u})^2}{2\lambda}=f(\lambda)-f(2\lambda).
```

沿倍增序列求和，两端极限为 $`u,0`$。按 $`d\lambda/\lambda`$ 从 $`l`$ 到 $`2l`$ 再平均，即得积分公式的系数，各非负核可直接交换。第 1 节误差经两种求和都至多

```math
 \ll Y^{-1}\sum_p N_p\log p
 = Y^{-1}\sum_x\log A(x)\ll XH/Y .
```

这证明 (1)。对截短式，每一素数少计的核至多 $`lu^2/2+1/(2^k l)\ll H^{-3}`$。由于 $`\log p\gg H`$，$`\sum N_p\ll X`$，乘 $`H/n`$ 后至多 $`O(H^{-2})`$。代入 634 式 (1) 得 (2)。

**边界。** 现在所需的方向是实际总损失不能比参照大太多。两矩阵分别满足同一高度上界，这本身不能作差。下一步检验能否只用一个共同尺度，把每个真标签所需的倍率直接写入整数块，仍使实谱不随中心改变。

Lean 核倍增消项、指数、对数中值系数与截尾代数。积分、总误差与归约为纸面证明。
