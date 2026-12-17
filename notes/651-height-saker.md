# 651 · 同乘一个对角因子，用三角形重数保留方差差的方向

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightSaker.lean)

对 [650](650-height-longtail.md) 的两张表，只把各自的维数乘以 $`\lfloor H^6\rfloor`$，即可恢复该篇式 (1) 的右端。无需知道两方差的大小次序。

## 1. 阈值差的总和

用 [646](646-height-mallard.md) 的记号，先考虑阶数 $`N`$、行列式绝对值相等且只有五因子的两阵，五处全部指数都在 $`[0,B]`$，$`B`$ 为整数。置

```math
 g(j)=L_{5,j}(D)-L_{5,j}(M),\qquad
 S=\sum_{j\in\mathbb Z}g(j)=\frac N2(\sigma_D^2-\sigma_M^2).
```

因为指数和相同，$`g`$ 在区间外为零。每个指数 $`a`$ 对从零到 $`B`$ 的阈值总和贡献 $`(B-a)(B-a+1)/2`$，取差后只有平方项留下。这里先求带号总和，若改为逐项取正部就不再得到方差差。

## 2. 从整数三角形到稀疏对角

选整数 $`K\ge1`$、实数 $`Q>0`$，满足 $`QK\ge1`$。取

```math
 t_i=Q(1-|i-K|/K)_+,\quad T_i=\sum_{a\le i}t_a,\quad
 r_i=\lfloor T_i\rfloor-\lfloor T_{i-1}\rfloor .
```

令 $`A`$ 的对角元 $`5^i`$ 出现 $`r_i`$ 次。重数非负，总数 $`\lfloor QK\rfloor`$。取 $`Q=K`$ 即得原样的整数三角形。由张量积指数相加和 646 式 (1)，

```math
 P=\frac{C(M\otimes A,D\otimes A)}{\log5}
 =\max_k\sum_j r_{k-j}g(j).
```

**有限界。** 写 $`\Delta g(j)=g(j+1)-g(j)`$，则

```math
 \boxed{|P-Q S_+|\le \frac QK\sum_j j|g(j)|+\sum_j|\Delta g(j)|.} \qquad (1)
```

事实上，将 $`r`$ 换成 $`t`$，误差为 $`\lfloor T_i\rfloor-T_i`$ 的一阶差分与 $`g`$ 的卷积，分部求和即得第二项。整数三角形时这项可以删去。再把 $`t_{k-j}`$ 换成 $`t_k`$，由于整个三角形包括两段零延拓都具有同一 Lipschitz 界，损失至多第一项。最后 $`\max_k t_kS=QS_+`$，正号取顶点，负号取支撑外。误差在取最大值前已对全部整数阈值一致成立。

## 3. 尺度

有 $`|g|\le NB`$、$`|\Delta g|\le N`$，后者是两个计数之差。对 650 的原表取 $`B=8L`$，新指数至多 $`8L+2K`$。将 (1) 乘以下式的归一化系数，并用 650 式 (2)，得到

```math
 \boxed{\frac{4dH_0^2}{nL^2 NQ}
 \frac{C(M\otimes A,D\otimes A)}{\log5}
 =\left(-J(n)/n-1/2304\right)_++o(1)
 +O\left(\frac{H^2L}{K}+\frac{H^2}{LQ}\right).} \qquad (2)
```

取 $`K=\lceil LH^3\rceil`$。原样三角形已经够用。改取 $`Q=H^6/K`$，显式误差仍为 $`O(1/H)`$，且最终 $`Q< 1`$，重数只有零或一。此时不需要 [649](649-height-goldeneye.md) 的正态替换或估计未知标准差。

逐中心证明 (2) 左边至多 $`1/4608`$ 仍是缺口。下一步检验能否先把移位并入一个端点，再用另一端的两个指示函数选择指数符号，让最大阈值精确落在同一个位置。

Lean 核三角数求和、端点斜率、累计取整和极值不等式。41,778 组有限检验覆盖面积和最大阈值误差。一般卷积界和原题归约为纸面。
