# 412 · 两阶子式的公因数与有界系数收缩

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightLily.lean)

[411](411-height-pond.md) 通过局部损失的近似式比较中心和移位。下面保持同一整数矩阵，用两个外幂把截断后的差**精确**放在一个公因数中。还可以预先写下整数线性组合，提取这个公因数的一个小倍数。需要的大小估计仍未解决。

## 1. 在同一处看两个阶数

沿用 [409](409-height-reef.md) 至 411 的记号。$`B`$ 是大素数带的乘积，$`N=2L`$，$`m=a+1`$ 有界，$`l_p=\min(k_p,a)`$。令 $`T=U_0\oplus\cdots\oplus U_a`$，各块 $`U_j(z)=u_jzv_j`$，四元数平方范数依次为 $`A_j,D_j=B^6/A_j`$。其中

```math
 A_0=B^2/d_n,\qquad A_j=B^2\prod_{p\mid B,\ k_p\ge j}p\quad(1\le j\le a).
```

用 $`G_r`$ 表示 $`T`$ 所有 $`m+r`$ 阶子式的正最大公因数。任取 $`p\mid B`$，按 409 的 Smith 计算，指数 0 至 6 依次有如下重数，

```math
 m,\quad c_p,\quad m-c_p-l_p,\quad 2l_p,\quad m-c_p-l_p,\quad c_p,\quad m.
```

整可逆变换不改变各阶子式生成的理想。因此 $`v_p(G_r)`$ 等于最小的 $`m+r`$ 个指数之和。跳过前 $`m`$ 个零以后，若 $`c_p=0`$ 仍至少有一个 2，因为 $`l_p\le m-1`$。再取满 $`m`$ 项时恰用一半的 3。因此

```math
 v_p(G_1)=2-c_p,\qquad v_p(G_m)=2m-c_p+l_p.
```

其他素数处均为零。取标准外幂基，令

```math
 Y=(\bigwedge^{m+1}T)^{\otimes(N-1)}\otimes\bigwedge^{2m}T,\qquad C=2(N-1)+2m.
```

将所有元素放在同一点，逐处最小赋值在张量积下相加。按 [12 月 14 日稿的限制公理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L135-L191)，通过提取最小赋值项和整倍数还原，尺度 1 的局部值就是负的最小赋值乘 $`\log p`$。这里的放置允许任意整线性组合。若行列分处两点，单次限制到标量只允许分离系数。记 $`G`$ 为 $`Y`$ 全部元素的正最大公因数，得到

```math
 G=G_1^{N-1}G_m=A_0^N\prod_{j=1}^a A_j,\qquad
 C\log B-\log G=\sum_{p\mid B}(Nc_p-l_p)\log p .
```

## 2. 需要哪一边的界

写 $`H=\log n`$，$`\Delta`$ 为中心减移位平均。用 [316 式 (3)](316-height-row.md) 的同弧同截断归约，

```math
 W=\frac{2H}{nN}(C\log B-\log G),\qquad
 \frac{J(n)}n=W-\frac{\Delta M}n-\frac{2H^2}{nN}\sum_{p\mid B}(k_p-l_p)+o(1).
```

确实，每个移位配对的权从 $`H\log p`$ 改成 $`H^2`$ 只差 $`O(H)`$，由 [410 式 (1)](410-height-flute.md) 及 Cauchy 有 $`\sum k_p\ll n/H`$。由 $`(k-2a)^2\ge0`$ 得到 $`4a(k-a)_+\le k^2`$。故减去的截断项介于 0 和 $`H^2 S_2/(2nNa)\le 2^{-21}`$ 之间。在充分大偶数上只须证明

```math
 \boxed{\log G\le C\log B-\frac{nN}{2H}
 \left(\frac{\Delta M}n-\frac1{2304}\right).}\qquad (1)
```

这留下了吸收趋零误差的余量。与 411 的损失判据归一化后相差趋零，两个判据在同一个临界阈值上未必逐项等价。

## 3. 整列的长度与标量

借用 [12 月 11 日稿的非零子式整除论证](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L519) 中的一步。任何不为零的整数线性组合绝对值至少是 $`G`$，因而只需找到足够小的一个。这里没有假定共享指标乘积和双误差分解。

全部实奇异值均为 $`B^{3((m+1)(N-1)+2m)}`$。任意非零整列经 $`Y`$ 作用后的长度至少为该数，指数比 $`C`$ 多 $`(3m+1)(N-1)+4m`$。由 [001 主弧展开](001-multiples-of-six.md) 及 $`|c_q(n)|\le\varphi(q)`$，$`\Delta M/n=O(\log Q_n)`$，这里用到 $`\sum_{q\le Q_n}1/\varphi(q)\ll 1+\log Q_n`$，展开 $`q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)`$ 即得。整列长度的对数因而超出 (1) 的右边，单个标量却不受这条下界限制。

## 4. 不用 Bézout 系数的提取

每个奇平方范数 $`d`$ 足够大时，选实坐标为 1（$`d\equiv3\bmod4`$）或 2（$`d\equiv1\bmod4`$）。余量模 4 为 2 或 1，由 [Legendre 三平方定理](https://www.cambridge.org/core/journals/mathematical-gazette/article/abs/threesquare-theorem-of-gauss-and-legendre/F5E4C8F7CD8BEC11CCB4F89488414648) 可选另三个坐标。奇范数和实坐标的选择保证本原。

暂略去块下标，写 $`u_0,v_0`$ 为实坐标，$`v_i`$ 为另外三项。令 $`R_i`$ 表示右乘纯虚基元 $`e_i`$ 的斜对称矩阵。令

```math
 x_0=\mathrm{tr}\,U,\quad x_i=-\mathrm{tr}\,(UR_i),\qquad
 X_{ji}=\sum_{r< s}(R_j)_{rs}(UR_iU^{\mathsf T})_{rs},\quad
 b_i=X_{jk}-X_{kj}
```

其中最后一式按 $`(i,j,k)`$ 循环取。每个 $`x_i`$ 至多用四个一次项。按斜对称性展开，$`X_{ji}`$ 是至多四个二阶子式的带符号和。

在标准基上左右乘的迹为两个实部之积的四倍，故 $`x_i=4u_0v_i`$，包括 $`i=0`$。又 $`UR_iU^{\mathsf T}`$ 为右乘 $`A\bar v e_i v`$。三个 $`R_j`$ 在严格上三角内两两正交且平方长为 2，所以 $`X`$ 是纯虚共轭作用 $`z\mapsto\bar v z v`$ 的矩阵乘 $`2A`$。用 $`w=(v_1,v_2,v_3)`$，这个作用为 $`(2v_0^2-D)z+2(w\cdot z)w-2v_0 w\times z`$。于是

```math
 \mathrm{tr}\,X=2A(4v_0^2-D),\quad b_i=8Av_0v_i,\quad
 \|X\|_{\rm F}^2=12A^2 D^2.
```

关键的两个恒等式是

```math
 6(\mathrm{tr}\,X)^2+3\sum_i b_i^2-2\|X\|_{\rm F}^2=192 A^2v_0^4,
 \qquad
 4(\mathrm{tr}\,X)x_0+\sum_i b_i x_i=96 A u_0v_0^3 .
```

在每个 $`m+1`$ 阶因子中取中心块的二阶和其他块的一阶，在 $`2m`$ 阶因子中每块取二阶。按块序排列，所有乘积都是原矩阵的相应子式。

- 中心有 $`N`$ 个二阶因子，因 $`N`$ 偶，两两用第一式。
- 每个移位块有一个二阶和 $`N-1`$ 个一阶，取二阶和一个一阶用第二式，其余一阶各取 $`x_0`$。

这样得到 $`Y`$ 的一次整线性组合，值为 $`KG`$。每个中心对给 $`K`$ 贡献 $`192 v_0^4`$，每个移位块贡献 $`96u_0v_0^3(4u_0v_0)^{N-2}`$。这给出 $`1\le K\le\exp(O(mN))`$。组合系数的绝对值之和至多为

```math
 1728^{N/2}(288\cdot4^{N-2})^a ,
```

直接代入迹、反对称差与一次项的系数和上界 12、8、4 即得。系数的选择只用分块与维数，不依赖素数配对。额外对数成本归一化后趋零。

**仍缺 (1)。** 这个收缩把全部未知大小保留在 $`G`$ 中。控制系数并没有给出收缩值的独立上界。下一步从同一个矩阵的模幂核格出发，检验其中的正交标架能否比较两类重数。

Lean 核验有限数组的内容乘法、端点和指数、截断、实尺度差、两条收缩公式代入后的代数及最终余量。Smith 型、四元数矩阵的收缩实现、外幂和渐近合并是纸面推导。
