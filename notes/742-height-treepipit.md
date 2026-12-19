# 742 · 用主弧截尾支付混合项，逐中心可用的最大宽度量级

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightTreePipit.lean)

保留 [741](741-height-rockpipit.md) 的 $`X,N,H,h,w,d,E_d,P`$ 和 [740](740-height-carrioncrow.md) 的 $`F_i,G_i,D,R,M_n`$，表长与范数都改用新阈值。置

```math
 k=\log h,\quad t=\log k,\quad L=ht/k,\quad
 S_n=\mathfrak S(n)-\mathbb A_s\mathfrak S(n+s),\quad
 T_n=S_n-M_n/n.
```

下文只取充分大的二次幂 $`X`$。在 $`0\le d=d(X)\le H/8`$ 内，有如下纸面判据

```math
 \boxed{\quad
 \frac{M_n-D/R}{n}\le S_n-\frac{F_0-F_1}{Rn}+o(1)
 \ \text{对全段偶数一致成立}
 \quad\Longleftrightarrow\quad d=o(H/L).\quad} \qquad (1)
```

因此在此宽度内，若能**独立**将右边不含误差的部分压到 $`1/2304`$，由 [712 第 4 节](712-height-magpiejay.md) 即够。这个有向表长下界仍待证明。

## 1. 费用的方向

左边减右边的无误差项等于

```math
 B_n-T_n+o(1),\qquad B_n=\frac{G_0-G_1}{Rn}.
```

由 [004](004-truncation.md) 与 712 的换权，$`T_n=\Delta(n)+o(1)\ge-o(1)`$，其中 $`\Delta(n)`$ 仅是 [044](044-prime-tail.md) 的中心主弧损失。移位奇异级数平均一致有界。由 [696 第 1 节](696-height-sombretit.md) 的混合上筛、741 的二次界及 740 的端点估计，

```math
 0\le G_0/(Rn)\ll\mathfrak S(n)(d+1)/H+o(1),
 \qquad 0\le G_1/(Rn)\ll (d+1)/H+o(1).
```

设 $`d=o(H/L)`$。当 $`\mathfrak S(n)\le 3e^\gamma L`$ 时 $`B_n=o(1)`$。其余中心有 $`n/\varphi(n)\ge\mathfrak S(n)>3e^\gamma L`$。由 044 式 (2) 取 $`c=0,A=2`$，有 $`T_n\gg k^2`$。这里该文 $`\log\log n=h+O(1/H)`$，阈值留有固定比例余量。又 $`B_n\ll h(d+1)/H+o(1)=o(k/t)`$，故 (1) 正向估计成立。

## 2. 让截尾很小的一群真实中心

反向取 $`g=2h(t-2)/k`$，$`Y=e^g`$，$`W_0=\prod_{p\le Y}p`$。下面可以取一个偶因子 $`W\mid W_0`$，只删至多一个大于 $`h`$ 的素因子，且 $`\sqrt X\le u\le 3X`$、$`(r,W)=1`$ 时

```math
 \sum_{p\le u,\ p\equiv r\bmod W}\log p
 =u/\varphi(W)+O(X e^{-c_0\sqrt H}).
```

理由见 [490 第 1 节](490-height-kittiwake.md) 及 [Assing 讲义式 (45)、推论 3 与定理 12](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf#page=88)。$`\log W_0\ll Y=H^{o(1)}`$，在模数上限 $`\exp(H^{1/3})`$ 内仅须排除一个可能的例外导子。它若整除初积，必有大于 $`h`$ 的素因子，因为导子超过每个固定次幂 $`H^A`$ 而不超过 $`h`$ 的素数乘积只有 $`H^{O(1)}`$。删该素因子即够。素数幂误差可略。[Mertens 乘积公式](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 给

```math
 W/\varphi(W)\sim 2e^\gamma L .
```

用尖括号记 $`X\le n< 2X,W\mid n`$ 上的均值。则

```math
 \langle |T_n|\rangle=o(1). \qquad (2)
```

确实，按 004 第 2 节的绝对误差式，除一致 $`o(1)`$ 外只需估计

```math
 \sum_{a\mid n}\frac{\mu^2(a)}{\varphi(a)}\min(1,\sqrt{a/Q_n}).
```

对 $`a\mid W_0`$ 的部分，由 044 第 4 节最后的指数矩上界取参数 2 即为 $`o(1)`$，只用 $`\log Q_n=2h+O(1)`$。其余项按某个 $`p\mid n,p>Y`$ 计，至多 $`O(h)\sum_{p\mid n,p>Y}1/(p-1)`$。倍数中有该因子的比例至多 $`O(1/p+W/X)`$，故均值 $`O(h/Y+h^2W/X)=o(1)`$，证得 (2)。

## 3. 同一群中心上的混合项

定义 $`\kappa_d=\log((1+2d/H)/(1-2d/H))`$。在上述全范围内，

```math
 \left\langle\frac{(P*E_d)(n)}n\right\rangle
 =\frac W{\varphi(W)}\kappa_d+o(1). \qquad (3)
```

固定半素数 $`y`$，有 $`(y,W)=1`$。在 $`x\equiv-y\bmod W`$ 上对 $`P(x)/(x+y)`$ 求和，限 $`X\le x+y< 2X,x>0`$。由上节分部求和得 $`\varphi(W)^{-1}`$ 乘对应的 $`dx/(x+y)`$ 积分，误差 $`O(e^{-c_1\sqrt H})`$，短于 $`\sqrt X`$ 的部分平凡估计。乘回 $`E_d(y)`$ 并除以中心个数 $`X/W+O(1)`$ 后仍为小量。

按 740 第 2 节取模数一，阈值改为 $`w`$，两素因子均大于 $`X^{1/3}`$，同样有任意对数幂精度的前缀估计。交换和与积分，得到

```math
 \frac{W}{X\varphi(W)}\int_X^{2X}\frac1u\int_0^u b(y)\,dy\,du+o(1),\qquad
 b(y)=\begin{cases}
 \log(\log(y/w)/\log w),&y\ge w^2,\\ 0,&y< w^2 .
 \end{cases}
```

在 $`X/H^3\le y\le 2X`$ 有 $`b(y)=\kappa_d+O(h/H)`$，截到零仍成立，较短部分用有界性。故得 (3)。

若沿子列 $`d\ge cH/L`$，其中 $`c>0`$ 固定，则 $`\kappa_d\ge4d/H`$。用非负性只舍中心二次项，移位项保留第一节上界，得

```math
 \langle B_n-T_n\rangle
 \ge (16e^\gamma-o(1))L d/H-o(1).
```

所以有真实中心违反 (1)。当 $`d\sim cH/L`$，还有 $`h(d/H)^2=o(1)`$，由 741 以及 $`\kappa_d\sim4d/H`$ 知此均值趋于 $`16e^\gamma c`$。

**边界。** 失败的是把两张范数表的全部差额交给主弧截尾。下一步直接拆分每行的分圆因子，将单端项留在判据内，只给不利方向的双合数项做上界。

Lean 核有向比较、误差乘权、平均取点与常数等。实验取三种区间、三种模数及两种截点，对照 18 次混合求和次序和 1,194 个截尾不等式。
