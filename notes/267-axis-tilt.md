# 267 · 三角形支撑上的精确初始斜率和二次误差

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisTilt.lean)

[266](266-axis-flag.md) 用词频把局部下界限制在对角块上。这里固定一个有限处，保留同一组坐标，在任意尺度上给出两边界。在零尺度附近，两界给出同一个导数。重数严格递增时，还有一段可以精确计算的区间。

## 1. 在对角块内重新分配概率

沿用 266 的三角化和各对角块内的整可逆行变换。左行记为 $`(i,j)`$，右颜色记为 $`k`$，非零位置必有 $`i\le k`$。记这些位置的中腿向量最小赋值为 $`d_{ij,k}`$，其中 $`d_{ij,i}=\gamma_{ij}`$。赋值仍用负对数，尚未乘尺度。置

```math
 A_i=\sum_j e^{-\lambda\gamma_{ij}/a},\quad
 Z_\lambda=\sum_i A_i^{a/(a+b)},\quad
 t_i=A_i^{a/(a+b)}/Z_\lambda,\quad
 x_{ij}=t_i e^{-\lambda\gamma_{ij}/a}/A_i .
```

令 $`L(\lambda)=(a+b)\log Z_\lambda`$。对任何按 266 放置的局部泛函，有

```math
 L(\lambda)\le\Pi_\lambda(T)
 \le\max_\mu\big\{a\mathcal H(p)+b\mathcal H(q)
                    -\lambda\sum_{ij,k}\mu_{ij,k}d_{ij,k}\big\}. \qquad (1)
```

右边遍历非零位置上的概率，左右边际是 $`p,q`$。确实，266 的词频下界可取任意左行分布，其右边际取组和。先在各组内优化，再优化组概率，得到 $`x,t`$ 和下界。上界按两端词频投影，从每块提出系数的最小赋值。整块的值由 [200 第 3 节](200-sum-pivot.md) 的位置凸性至多是左右词数的对数分别乘 $`a,b`$ 后相加。每个非零词都有某个联合频数，故可用右端极大值。普通和界的对数损失除以幂次后趋零。

## 2. 每向右越过一组要付多少

记相对熵为 $`D`$，并定义

```math
 E_{ij,k}=\lambda(\gamma_{ij}-d_{ij,k})-b\log(t_k/t_i),\quad
 z=\max\left(\{0\}\cup
   \left\{\frac{E_{ij,k}}{k-i}:k>i,\ d_{ij,k}\ \text{存在}\right\}\right).
```

式 (1) 右端花括号内的量减去 $`L(\lambda)`$，正好是

```math
 -aD(p\Vert x)-bD(q\Vert t)+\sum_{ij,k}\mu_{ij,k}E_{ij,k}.
```

这由 $`-a\log x_{ij}-b\log t_i-\lambda\gamma_{ij}=L(\lambda)`$ 直接展开。对角的 $`E`$ 恒为零。将每个 $`E`$ 上界为 $`z(k-i)`$，把左右概率分别极大化，得

```math
 \begin{aligned}
 0\le\Pi_\lambda(T)-L(\lambda)
 &\le a\log\sum_i t_i e^{-zi/a}+b\log\sum_i t_i e^{zi/b}\\[2pt]
 &\le \frac{(m-1)^2}{8}\left(\frac1a+\frac1b\right)z^2 .
 \end{aligned}\qquad (2)
```

最后一步对固定的 $`t`$ 展开 $`\log\sum_i t_i e^{ui}`$。其二阶导数是重新加权后序号的方差，至多 $`(m-1)^2/4`$，这也可由减去区间中点后取平方看出。两个一阶项相消。

所以在任何给定尺度，如果所有 $`E_{ij,k}\le0`$，下界就是精确值。对 (1) 的熵极大值，条件也必要。若某个 $`E`$ 为正，取对角最优分布，移该行极小质量到相应右列，左边际不动，右相对熵只增加二阶小量。但 (1) 的上界未必取到，不能由这个扰动断言真实值已经增大。

## 3. 零尺度斜率

在 $`\lambda=0`$ 时 $`t_i`$ 随 $`w_i`$ 不减，所有 $`E`$ 非正。对固定张量，光滑性和有限性给 $`z=O(\lambda)`$。若所有重数互异，非对角处严格为负，故在一段正尺度上 $`z=0`$。即使有并列，由 (2) 及求导也有

```math
 \boxed{\lim_{\lambda\downarrow0}
 \frac{G(T)-\Pi_\lambda(T)}{\lambda}
 =\sum_{ij}r_{ij}\gamma_{ij}},\qquad r_{ij}=x_{ij}(0).
 \qquad (3)
```

由 266 式 (2)，右端只用两端前缀外积和中腿逐组外积。结合该篇的整体估计，各处初始损失的加权和仍受扣去半个行熵后的高度限制。所有余项常数都允许依赖原张量，不能随意把这个极限与题面的偶数极限交换。

## 4. 回到两色

在 [261](261-axis-gate.md) 的 2 处取 $`a=b=1`$，先列出重数 $`M`$，再列出 $`P`$。把正色放到右侧第二坐标，负色化成 $`(2,1)`$。两组对角赋值为 $`\log 2,0`$，非对角赋值为 0。非对角条件即

```math
 \lambda\log 2\le\tfrac12(\log(P/M)+\lambda\log 2)
 \quad\Longleftrightarrow\quad 2^\lambda\le P/M .
```

这给出 261 的平方根分支，另一分支由该篇的包含矩阵补齐。在 [262](262-axis-bias.md) 指定的尺度上，条件恰是 $`P\ge3M`$。因此单用对角精确性仍然要判断原来的重数方向。下一步固定两条行号腿，允许任意颜色矩阵，用各行词频的 Smith 层计算超出对角区间的局部值。

[AxisTilt.lean](../lean/AxisTilt.lean) 严格通过 8 条有限声明，限标准三公理子集。包括熵项合并、越组代价求和、方差代数、余项夹逼和两色条件。词频极限、熵优化和求导为纸面证明，原题待证。
