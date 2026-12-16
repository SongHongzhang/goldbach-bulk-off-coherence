# 418 · 每个移位只用一个块，层数恰好减半或加倍

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightKite.lean)

[417](417-height-ibis.md) 保留了移位乘积中各素数出现多少次，再按阈值分块。现在改为逐移位和中心比较。仍用同一个法向量和同一球面。无需二阶矩、截断或指数取整。

## 1. 先在每个素数处相消

沿用 417 的 $`Y_w,\mu_w,B,b=B^3,V,N=|V|,H=\log n`$，令 $`D_i={\bf1}_{p^i\mid t}`$，$`c={\bf1}_{p\mid F(n)}`$，$`s={\bf1}_{p\mid F(v)}`$。对每个 $`v\in V`$ 定义对角投影

```math
 T_{p,v}=D_2+(1-D_2)(1-c)s-(D_2-D_3)c(1-s).
```

$`c=s`$ 时两个修正同时为零。最简分母指 $`y/b`$ 的最小正分母。因第一坐标能检测所有整除，其局部指数为 $`3-\min(3,v_p(t))`$，在零类取 0。

| $`s-c`$ | 投影 | 允许的最简分母指数 | 层数 |
| --- | --- | --- | --- |
| $`-1`$ | $`D_3`$ | 0 | 1 |
| 0 | $`D_2`$ | 0, 1 | 2 |
| 1 | 恒等 | 0, 1, 2, 3 | 4 |

令 $`\mathcal D_v`$ 为各处都通过的 $`d\mid b`$，每个最简分母的理想方向数为 6。用 $`s_{p,v},c_p`$ 恢复下标，记

```math
 R_v(w)=\sum_{t\bmod b}\mu_w(t)\prod_{p\mid B}T_{p,v}(t),\qquad
 I_v=6|\mathcal D_v|=6\cdot2^{\omega(B)+\sum_{p\mid B}(s_{p,v}-c_p)}.
```

这里每个点只计一次。$`R_v(w)\le I_v`$ 来自 [416 第 2 节](416-height-pike.md)。

## 2. 同时控制增长中的一族分母集

对任意非空的分母子集 $`\mathcal D`$，记 $`r_d(w)`$ 为最简分母 $`d`$ 的实际方向数，定义

```math
 L_{\mathcal D}=1-\frac{\sum_{d\in\mathcal D}r_d(w)}{6|\mathcal D|},\quad
 E_{\mathcal D}=\frac{\#\{d\in\mathcal D:r_d(w)=0\}}{|\mathcal D|}.
```

先均匀取本原 $`w`$。由 416 第 3 节，$`\mathbb E L_{\mathcal D}\le\sum_{p\mid B}\rho_p=O(H^{-1})`$。为保住对数，还要估计第二项。固定 $`d`$，在八个代表中均匀再取一个。模每个 $`p\mid d`$，三对方向中至多删一对，删一对的概率为 $`3\rho_p`$。不同素数处核线独立，若六个方向全部消失，必须至少三处删除。因此

```math
 \Pr(r_d=0)\le \frac{1}{6}\left(3\sum_{p\mid B}\rho_p\right)^3=O(H^{-3}).
```

此处只用同一分母内的独立性。对分母平均即得 $`\mathbb E E_{\mathcal D}=O(H^{-3})`$。再条件化到 417 的可用方向，两种非负期望的界仍成立。

给定任意 $`K=o(H^3)`$ 个这样的非空子集（可重复，预先确定），两项分别对它们求和。由 Markov 不等式，同时使两个和不超过各自期望的四倍是可能的。于是每项 $`E_{\mathcal D}\le1/4`$，因为其和为 $`o(1)`$。非空的方向至少有一对，故

```math
 1-L_{\mathcal D}\ge(1-E_{\mathcal D})/3\ge1/4,\qquad
 \sum_{\mathcal D}-\log(1-L_{\mathcal D})\le4\sum_{\mathcal D}L_{\mathcal D}\ll K/H .
```

这一步允许每个移位单占一块。只用亏损的一阶矩来控制其总和，还不能保证每块都远离零。

## 3. 无截断的充分条件

以 $`w`$ 遍历可用方向，令

```math
 R_*=\max_w\prod_{v\in V}R_v(w),\qquad R_0=(6\cdot2^{\omega(B)})^N.
```

取 $`K=N\asymp H`$，第 2 节给出 $`0\le\log(\prod_v I_v/R_*)\ll1`$。于是

```math
 \log_2(R_0/R_*)=\sum_{p\mid B}(Nc_p-k_p)+O(1),
 \qquad k_p=\sum_{v\in V}s_{p,v}.
```

由 [409 式 (1)](409-height-reef.md)，把带内 $`(\log p)^2`$ 换成 $`H^2`$ 的归一化代价是 $`O((1+\log H)/H)`$。保留 [001](001-multiples-of-six.md) 的实际主弧和同一截断，得到

```math
 \frac{J(n)}n=\frac{2H^2}{nN}\log_2(R_0/R_*)-\frac{\Delta M}n+o(1).
```

因此逐个充分大偶数只须证明

```math
 \boxed{\frac{2H^2}{nN}\log_2(R_0/R_*)\ge\frac{\Delta M}n-\frac1{2304}.} \qquad (1)
```

这一上界仍未证。把 $`c,s`$ 交换，两投影之差恰为 $`(s-c)(1-D_3)`$。下一步保留每个素数的单独贡献，检验能否在相同的 Fourier 采样点上同时读出实际主弧，避免估算两个独立的大量。

Lean 核验交换、同时命中、单处和有限乘积层数、三次项、保留下限、对数代价及余量。方向分布、选取和渐近归约为纸面推导。
