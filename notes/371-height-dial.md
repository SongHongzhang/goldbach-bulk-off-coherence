# 371 · 从一次总损失读出行列式的符号

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightDial.lean)

对 [370](370-height-tint.md) 的整数矩阵 $`M`$，只取行列式的绝对值会丢掉唯一待判的方向。先加一个单位阵，把行列式固定到模 4 的一个类中。下面给出两种判据。一个只用一张表和尺度 1，取精确有理数余数。另一个允许实数误差，用两张表和同一小尺度。输入均直接由 $`M`$ 给出。

## 1. 两点总损失

对 $`m`$ 阶满秩整数矩阵 $`B`$，记正 Smith 因子为 $`d_j`$，取正尺度，两点距离为 1。用 [OpenAI 12 月 14 日稿的两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 写

```math
 R_p(B;\lambda)=\frac1m\sum_j p^{-\lambda v_p(d_j)},\qquad
 \mathcal L_\lambda(B)=-\sum_p\log R_p(B;\lambda).
```

这是同一尺度上所有有限处损失之和。仅整除行列式的素数可能有贡献。以下只用矩阵的公式，不要求在别的放置上知道泛函。

## 2. 尺度为一时的奇分母余数

若 $`m`$ 和 $`\det B`$ 都是奇数，则每个 $`R_p(B;1)`$ 都有奇分母和奇分子。把奇分母有理数按分母模 4 的逆元约化，则

```math
 \boxed{\exp(-\mathcal L_1(B))\equiv |\det B|\pmod 4.} \qquad (1)
```

事实上 $`p=2`$ 的因子为 1。其余每个 $`p`$ 处置 $`a_j=p^{-v_p(d_j)}`$。所有 $`a_j`$ 模 4 都等于各自的逆，且 $`a_j-1`$ 均为偶数，故

```math
 \frac1m\sum_j a_j
 =1+\frac1m\sum_j(a_j-1)
 \equiv 1+\sum_j(a_j-1)
 \equiv\prod_j a_j\pmod 4.
```

对所有素数相乘得到 (1)。特别地，只有模 4 余 3 的素数处能改变结果。这里要取有理数乘积的余数，不能对实对数直接取余。

取 $`B=I_s+4M`$，若 $`s`$ 偶则再直和一维单位阵。行列式模 4 余 1，故非零，且

```math
 \det B>0 \quad\Longleftrightarrow\quad
 \exp(-\mathcal L_1(B))\equiv1\pmod4. \qquad (2)
```

370 中 $`f\ge0`$ 时 $`B`$ 正定。若 $`f\le-1/3000`$，加单位阵不足以改变全 1 方向在原块上的严格负号，原来的零和子空间仍然正定，恰有一个负特征值。因此逐充分大偶数证 (2) 右端就够。

这项判据也可用足够精确的实值判断。令 $`D=|\det B|`$，$`U`$ 为不小于 2 的整数上界，可取各行欧氏长度向上取整的乘积。每个非平凡因子分母整除 $`mp^{v_p(D)}`$。总分母至多为 $`U m^{\lfloor\log_2 U\rfloor}=L`$，因为不同素因子个数至多为 $`\lfloor\log_2 U\rfloor`$。分母至多 $`L`$ 的两个不同有理数相距至少 $`1/L^2`$。误差严格小于 $`1/(2L^2)`$ 即可唯一复原。此处 $`\log L=O(s\log^2 s)`$，下一种判据只需多项式精度。

## 3. 两个相反的秩一改动

写 $`e=\mathbf1`$ 为 $`s`$ 维全 1 列，$`J_0=ee^{\mathsf T}`$。由 370，

```math
 A=M+I_s/4=K+65536f J_0,\qquad
 6s I_s\le K\le 11s I_s .
```

以下矩阵不需预先知道 $`K`$。置 $`u=e^{\mathsf T}K^{-1}e`$，则 $`1/11\le u\le1/6`$。令 $`x=65536f+1/u`$。直接按列展开，含两个新增列的项都消失，得到

```math
 \det(I_s+4M\pm4tJ_0)=4^s\det(K)\,u(x\pm t). \qquad (3)
```

对任意整数 $`t`$，左边均为模 4 余 1 的整数。特别地 $`x`$ 不为整数。若 $`f\ge0`$ 则 $`x\ge6`$，若 $`f\le-1/3000`$ 则 $`x< -10`$。又 $`|x|=O(h)`$，故最终 $`|x|\le s`$。

对 $`t=1,2,4,\ldots,2^{\lfloor\log_2 s\rfloor}`$，将 (3) 左边对应的矩阵按正负号分别直和，记成 $`B_+,B_-`$。若 $`x>0`$，每块都有 $`|x+t|\ge|x-t|`$。当 $`x\ge6`$，至少一块满足 $`t\le x\le 2t`$，比值至少为 3。负方向互换正负号。因此

```math
 G=\log|\det B_+|-\log|\det B_-|
 \begin{cases}
 \ge\log 3 & (f\ge0),\\ \le-\log 3 & (f\le-1/3000).
 \end{cases}
```

此处直和用于乘起行列式。各块局部损失的和一般不等于直和的局部损失，下面直接估计整张表。

## 4. 两张表只需同一实尺度

对第 1 节的任意满秩矩阵，有

```math
 0\le\log|\det B|-\frac m\lambda\mathcal L_\lambda(B)
 \le\lambda(\log|\det B|)^2 . \qquad (4)
```

固定 $`p`$，置 $`b_j=v_p(d_j)\log p`$。由 Jensen，$`-\log R_p\le\lambda\sum b_j/m`$。反过来，使用 $`-\log y\ge1-y`$ 与 $`e^{-z}\le1-z+z^2`$（$`z\ge0`$），误差至多为 $`\lambda^2\sum b_j^2/m`$。所有 $`b_j`$ 非负，全部平方和不超过总和的平方。相加即得 (4)。

取 $`m=s(1+\lfloor\log_2 s\rfloor)`$、$`\lambda=s^{-3}`$。两矩阵各项均为 $`O(s)`$，按块的 Hadamard 界给 $`\log|\det B_\pm|=O(s\log^2 s)`$。于是 (4) 的误差为 $`o(1)`$，对所有允许的字符组一致。定义

```math
 T=\frac m\lambda
   \big(\mathcal L_\lambda(B_+)-\mathcal L_\lambda(B_-)\big).
```

对充分大的偶数，

```math
 \boxed{ f\ge0\ \Longrightarrow\ T>3/4,\qquad
 f\le-1/3000\ \Longrightarrow\ T< -3/4.} \qquad (5)
```

所以逐充分大偶数找到一组使 $`T\ge0`$ 即够。若两份损失各自误差至多 $`\lambda/(8m)`$，用所得近似量非负也够。

(2) 和 (5) 都保留了方向。它们没有提供实际计数的方向下界。下一步检验能否在不改变矩阵条目增长阶的条件下把 (5) 的尺度固定为 1，特别要看大素数处的饱和是否会改变比较。

[HeightDial.lean](../lean/HeightDial.lean) 严格核验十二条有限声明，包括矩阵行列式的模 4 同余、乘积、符号、有理数间隔、倍长比较和指数界。局部公式的应用、谱估计与极限推论是纸面证明。原题未证。
