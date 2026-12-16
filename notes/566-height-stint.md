# 566 · 两向同步翻转，预先固定的整基可以只付线性代价

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightStint.lean)

[561](561-height-monal.md) 给出了两向翻转的线性下界。[565](565-height-quailfinch.md) 要求两向数量接近平衡。这里构造完全平衡时的一个例子，给出同阶上界。

**纸面定理。** 对任意正整数 $`a,b=a+1`$，有十六阶对角表 $`D`$，两种标记各八个，有两端整可逆换基 $`U,V`$，使 $`A=UDV`$ 满足 $`AA^{\mathsf T}=abI`$。事前指定四个互不相交的异值对。任意选择其中 $`k`$ 对，同时交换各对内的标记，所得 $`D'`$ 满足

```math
  M=U(D'-D)V,\qquad
  \boxed{\|M\|_{\mathrm F}^2=(6a+1)k,\qquad E(UD'V)=(6a+3)k.} \qquad (1)
```

这里 $`E`$ 是 [556](556-height-longspur.md) 的行列式切线损失。取直和可令可选对数任意大。这不是在每张新表上重选换基。

## 1. 从四个点积出发

先令 $`a=t^2+1`$，$`t`$ 可为实数。要使 $`uv^{\mathsf T}-xy^{\mathsf T}`$ 短，先试第一端 $`u-x`$ 只有一个单位向量，第二端也只相差有界向量。同时第一端的对偶列 $`p,q`$ 应满足

```math
 u^{\mathsf T}p=x^{\mathsf T}q=1,\qquad u^{\mathsf T}q=x^{\mathsf T}p=0.
```

取 $`u=(1,-1,t,0)^{\mathsf T},\ x=(0,-1,t,0)^{\mathsf T}`$，$`p=(1,0,0,t)^{\mathsf T},\ q=(-1,-1,0,t)^{\mathsf T}`$。四个条件成立。将两列放在第一和第三位，下面给出完整的补列和第二端。

```math
 D_0=\mathrm{diag}(a,a,b,b),\quad
 U_0=\begin{pmatrix}1&-t&0&-t\\-1&2t&-1&2t\\t&3&t&2\\0&1&0&1\end{pmatrix},
 \qquad V_0=\begin{pmatrix}1&-1&t&0\\0&t&-2a-1&1\\-1&0&t&0\\0&-t&2a&-1\end{pmatrix}.
```

直接相乘，记 $`A_0=U_0D_0V_0`$，$`M_0=U_0\,\mathrm{diag}(1,0,-1,0)V_0`$，则

```math
 A_0=\begin{pmatrix}a&-1&0&t\\1&1-t^2&-t&-2t\\-t&-2t&-1&t^2-1\\0&-t&a&-1\end{pmatrix},
 \quad M_0=\begin{pmatrix}1&-1&t&0\\-2&1&0&0\\2t&-t&0&0\\0&0&0&0\end{pmatrix}.
```

有 $`A_0 A_0^{\mathsf T}=abI`$，$`\|M_0\|_{\mathrm F}^2=6a+1`$，$`\langle A_0,M_0\rangle=1`$。特别 $`|\det U_0\det V_0|=1`$，当 $`t`$ 为整数时两端都整可逆，四阶已经解决一对。行列式绝对值在交换后不变，故损失就是平方范数的增量，须再加二。

## 2. 消去根号

给定任意 $`a`$，取 $`t=\sqrt{a-1}`$。由四平方定理，存在四阶整数矩阵 $`T`$ 满足 $`T^{\mathsf T}T=t^2I`$。取四个平方根系数作四元数的坐标，用其左乘矩阵即可。令 $`S=T/t`$，在 $`t=0`$ 时改取 $`S=I`$。定义正交矩阵

```math
 G=\mathrm{diag}(I,S,I,S),\quad H=\mathrm{diag}(I,I,S,S),\quad
 U=H(U_0\otimes I)G^{\mathsf T},\quad V=G(V_0\otimes I)H^{\mathsf T}.
```

各块为四阶。查看上面的两张表，所有含一次 $`t`$ 的块都变为整数倍的 $`T`$ 或 $`T^{\mathsf T}`$，其余非零块都是整数倍的单位阵。因此两端都是整矩阵。取 $`D=D_0\otimes I`$，$`G`$ 与它交换，故 $`A=H(A_0\otimes I)H^{\mathsf T}`$。由行列式绝对值之积为一，两端均整可逆。

将第一、第三块中同序的坐标配对。选中的坐标由四阶零一对角阵 $`P`$ 表示。由于 $`G`$ 在这两块都取恒等，恰有 $`M=H(M_0\otimes P)H^{\mathsf T}`$。内积和平方范数都乘以 $`\mathrm{tr}(P)=k`$，即得 (1)。

**边界。** 只用共用基时的实处代价。若还要求保留 [555](555-height-sawbill.md) 的二进标记，可取 $`a\equiv1\bmod4`$。两张表数量平衡没有保证位置配对。下一步检验一套基能同时容纳多少种配对，特别是只将一对中的一个位置改配时会发生什么。实际素数上的 [564 式 (3)](564-height-spurfowl.md) 仍需独立上界。

Lean 在整数参数上核验四阶的一个逆矩阵、两次矩阵乘积、正交性、代价和交叉项。实参数多项式恒等式、四平方提升及归约为纸面证明。
