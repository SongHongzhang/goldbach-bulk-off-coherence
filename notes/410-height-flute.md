# 410 · 一个四阶矩阵，素数指数降到移位数的平方根

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightFlute.lean)

[409](409-height-reef.md) 的两张四阶矩阵用同一尺度相减，素数指数与移位数 $`N`$ 同阶。下面只构造一张矩阵，基准是只须移位信息及素数带即可写下的显式和。关键是把中心出现一次和移位出现一次区别处理。

## 1. 移位的二阶矩

沿用 409 的 $`H,h,B,N,d_w`$。对 $`p\mid B`$ 置

```math
 c_p={\bf1}_{p\mid d_n},\qquad
 k_p=\sum_{v\in V}{\bf1}_{p\mid d_v},\qquad S_2=\sum_{p\mid B}k_p^2 .
```

由 [106 第 3 节](106-critical-band.md) 得

```math
 S_2\ll n/H,\quad
 \sum_{p\mid B} c_p\ll nh/H^2,\quad
 \sum_{p\mid B}c_pk_p\ll n\sqrt h/H^{3/2}. \qquad (1)
```

具体地，先去掉 $`p>n`$ 和小端不超过 $`n^{1/3}`$ 的配对，只影响 $`O(\sqrt n+Nn^{1/3})`$ 个位置，每处代价至多 $`N^2`$。其余配对符合 106 的高素数范围。展开平方，按该篇式 (4) 和其后的筛界，对角合计 $`O(Nn/H^2)`$，非对角合计 $`O(N^2n/H^3)`$，且 $`N\asymp H`$。第二条由 [003](003-energy.md) 给出，最后用 Cauchy 不等式。

## 2. 从移位二阶矩选定精度

置

```math
 a=\max\left(1,\left\lceil\frac{2^{20}H^2 S_2}{nN}\right\rceil\right),\quad
 s=\left\lceil\sqrt{a^2+2aN}\right\rceil,\qquad K=s+1.
```

于是 $`a=O(1)`$、$`K\asymp\sqrt N`$。在每个位置取整数

```math
 r_p=\begin{cases}
 s,&c_p=1,\\ \max(a-k_p,0),&c_p=0 .
 \end{cases}
```

先令 $`Q=B^K,\ A=\prod_{p\mid B}p^{K-r_p}`$。按 409 第 2 节，用平方范数分别为 $`A,Q^2/A`$ 的本原四元数左右相乘。所用证明只需 $`A\mid Q`$，中间指数相等也适用。所得整数矩阵本原，实奇异值全为 $`Q`$，在带内的 Smith 指数为

```math
 0,\quad K-r_p,\quad K+r_p,\quad 2K.
```

其对数实高度为 $`K\log B+\log 2\asymp n\sqrt N`$。基准不必分解四元数。

## 3. 二次读数和原题余量

仍取两点距离 1，尺度 $`\lambda=1/(KH^2)`$。记总局部损失为 $`D`$，令

```math
 D_0=\sum_{p\mid B}\log
 \frac4{(1+p^{-\lambda(K-a)})(1+p^{-\lambda(K+a)})},
 \qquad W=\frac{4(D_0-D)}{naN\lambda^2}.
```

按 [409 第 4 节](409-height-reef.md) 的同一公式展开到二次项，每处余项 $`O(H^{-4})`$。乘归一化系数后误差为 $`O(K^2/(aNH))=O(1/H)`$，所以

```math
 W=\frac1{naN}\sum_{p\mid B}(r_p^2-a^2)(\log p)^2+o(1).
```

设 $`E_p=r_p^2-a^2-2a(Nc_p-k_p)`$。若 $`c_p=0`$，则 $`0\le E_p\le k_p^2`$，包括 $`k_p>a`$ 的截断情形。若 $`c_p=1`$，则 $`0\le E_p\le 2s+2ak_p`$。后一类按 (1) 归一化后只付 $`O(h/\sqrt N+\sqrt{h/H})=o(1)`$。前一类用 $`\log p\le2H`$，得到

```math
 0\le \frac{\sum_{p\mid B}E_p(\log p)^2}{naN}
 \le\frac{4H^2 S_2}{naN}+o(1)\le 2^{-18}+o(1).
```

由 409 式 (1)，现在有

```math
 W-\frac{\Delta M}n-2^{-18}-o(1)\le
 \frac{J(n)}n\le W-\frac{\Delta M}n+o(1).
```

因此足够证明逐大偶数的单矩阵上界

```math
 \boxed{\displaystyle D\le D_0-
 \frac{naN\lambda^2}{4}\left(\frac{\Delta M}n-\frac1{2304}\right).}
 \qquad (2)
```

因为 $`1/2304+2^{-18}<1/1152`$。这个上界仍未证明。若要求双向误差都趋零，可令 $`a`$ 再至少等于 $`\lceil\log h\rceil`$，此时 $`K\asymp\sqrt{N\log h}`$。

## 4. 为什么这里出现平方根

最先尝试的是有向偏移 $`N/2+Nc_p-2k_p`$，其平方减 $`N^2/4`$ 等于

```math
 2N(Nc_p-k_p)+4k_p^2-4Nc_pk_p.
```

按 (1) 能用，但需要线性大小的指数范围。上面的改法先看中心单独出现时该付多少，不要求移位和中心共用同一增量。

在二次读数上有一个简单限制。若无事件、单次移位、仅有中心的三个偏移分别为整数 $`a_0,b_0,c_0`$，绝对值都至多 $`K`$，并要求

```math
 0< a_0^2-b_0^2,\qquad c_0^2-a_0^2\ge (N/2)(a_0^2-b_0^2),
```

则 $`K^2\ge N/2`$。第 2 节的取值满足这两个条件。此限制针对用平方差逐格匹配这两个幅度的办法。下一步在同一四阶构造上改用指数衰减区间，检验完整局部值能否以对数级指数分辨两者。

Lean 核验两种格的余项、初始偏移恒等式、对称二次项、归一化、余量、整数间距后的大小界与判向。筛法、四元数实现、张量公式和渐近合并为纸面推导。
