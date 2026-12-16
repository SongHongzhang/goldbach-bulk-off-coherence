# 425 · 从长移位的奇偶到单个素数处的有向读数

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightPuffin.lean)

[424](424-height-rook.md) 允许任意次短移位。解除步长限制后，只用一次移位就可逐点辨认频率。将同一操作用于小端素数，再把反射的两类特征空间分开，可在一张整数方阵上，用**一个固定素数、一个固定尺度**精确读出全圆项需要的有向计数。矩阵全部实奇异值都是 5。

## 1. 位置由奇偶确定

对奇素数 $`p`$，设 $`U=-U\subseteq\mathbb F_p`$，$`P`$ 为该 Fourier 频率集的正交投影。用 [422](422-height-finch.md) 的 $`D=D_p`$。则

```math
 \mathrm{rank}(P D^{2h}P)\equiv {\bf1}_{h\in U}\pmod2 .
```

秩等于 $`x,x+2h\in U`$ 的起点个数。反射 $`x\mapsto-2h-x`$ 将这些点配对，只可能留下 $`-h`$。所以已知秩 $`|U|`$ 后，验证候选集本身的所有位置就足以认证整集。对 [421](421-height-lynx.md) 每行至多用 $`12Q`$ 次。

更一般地对任意集合 $`S`$，令 $`P_S`$ 为它的投影。$`P_S D^{2w}P_{-S}`$ 的秩等于 $`x,2w-x\in S`$ 的个数，奇偶为 $`{\bf1}_{w\in S}`$。这里没有把 $`S`$ 强行对称化。

## 2. 用反射消去成对部分

令 $`S`$ 为 [409](409-height-reef.md) 的小端奇素数集，$`d=|S|`$。对大带素数 $`p`$ 和 $`w\in\{n\}\cup V`$，在同一组标签 $`S`$ 上定义整数矩阵

```math
 A_{p,w}(q,q')={\bf1}_{q+q'\equiv 2w\bmod p}.
```

这是上节第二个算子在输入端把 $`-q'`$ 改标为 $`q'`$ 后得到的矩阵。因为 $`q< p`$，它是对称部分置换，分解成零单点、固定点和互换对。于是 $`A^3=A`$，且

```math
 \mathrm{tr}(A_{p,w})={\bf1}_{w\bmod p\in S\bmod p}=:c_{p,w}.
```

按 409 的奇数商，固定点恰好满足 $`p+q=w`$。对每个 $`p`$ 取 $`N=|V|`$ 份 $`A_{p,n}`$ 和各一份 $`-A_{p,w}`$（$`w\in V`$）。记直和为 $`A`$，阶数为 $`m=2Nd\cdot\#\{p\}`$。于是

```math
 \mathrm{tr}(A)=\sum_p\left(Nc_{p,n}-\sum_{w\in V}c_{p,w}\right)=:T_*.
```

接下来不对每个秩分别取奇偶，也不先取迹。直接在这张带符号的部分置换上套固定多项式。

## 3. 同一组整数系数

设

```math
 B=\begin{pmatrix}-1&-2\\2&-1\end{pmatrix},\qquad
 F(Z)=5I_{2m}+Z\otimes B,\qquad
 M=F(A^2+A)\oplus F(2I_m+A-A^2).
```

对 $`A`$ 的每个特征值 $`a=-1,0,1`$，两个多项式值 $`a^2+a,2+a-a^2`$ 都在 $`\{0,2\}`$ 中，取 2 的个数为 $`1+a`$。所以在 $`2m`$ 个二阶块中，有 $`k=m+T_*`$ 个

```math
 R=5I_2+2B=\begin{pmatrix}3&-4\\4&3\end{pmatrix},
```

其余为 $`5I_2`$。实数上可正交换基得到此分块，故 $`M^{\mathsf T}M=25I_{4m}`$，$`\det M=5^{4m}`$。

在 5 处也可以整可逆换基。每个带正负号的互换对都用和、差两个向量，换基行列式为 $`\pm2`$。$`R`$ 的 Smith 因子为 $`1,25`$，所以 $`M`$ 在 5 处的指数 0、1、2 分别有 $`k,4m-2k,k`$ 个。特别地，$`\mathrm{rank}_{\mathbb F_5}M=m+T_*`$。其他有限处都没有损失。

## 4. 一个局部值

按 [12 月 14 日稿两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，距离和尺度均取 1，令 $`P_1(M)`$ 为 5 处的值。写 $`t=1/5`$，则

```math
 e^{P_1(M)}=k(1+t^2)+(2m-k)2t=4mt+k(1-t)^2.
```

故 $`e^{P_1(M)}=(36m+16T_*)/25`$。以 $`H=\log n`$，由 [409 式 (1)](409-height-reef.md) 把 $`(\log p)^2`$ 换成 $`H^2`$ 后，得到

```math
 \frac{J(n)}n=\frac{2H^2}{nN}\frac{25e^{P_1(M)}-36m}{16}
 -\frac{\Delta M(n)}n+o(1).
```

此处 $`\Delta M(n)`$ 仍指 [001](001-multiples-of-six.md) 的主弧差。逐个充分大偶数只须证明

```math
 \boxed{25e^{P_1(M)}-36m\ge \frac{8nN}{H^2}\left(\frac{\Delta M(n)}n-\frac1{2304}\right).}\qquad (1)
```

这是真实输入的下界问题。固定实范数和行列式不提供这个方向。例如在一般带符号部分置换上换 $`A`$ 为 $`-A`$，两者不变，有向项却反号。

矩阵阶数为 $`O(n^2/H)`$，而 (1) 关心的变化尺度只有 $`n/H`$。下一步把所有大端素数共享的标签合并，检验能否将矩阵阶数降到与变化同阶，同时保留单个局部值的精度。

Lean 中的 `involutionBit`、`reflectedBit`、`shiftedBit` 核验了有限集合的奇偶公式，另有旋转、两个多项式、计数与余量的有限运算。Fourier 化、整换基、Smith 计算和解析归约为纸面证明。
