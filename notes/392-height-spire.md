# 392 · 原扰动盒能覆盖多少分裂素数

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightSpire.lean)

[391](391-height-frost.md) 用到的每个分裂素数，在每个指定根上都有近似均匀的命中概率。即使只要求每个素数在**某个**根上有**正**命中概率，能达到的范围也有上限。

对每个 $`d\mid m,\ d>2`$ 取 $`X_d\ge Y`$。假设对所有 $`Y< p\le X_d,\ p\equiv\pm1\bmod d`$，至少存在一种合法扰动使 $`P`$ 在该阶有模 $`p`$ 的零点。扰动可以随素数和阶任意改变。则

```math
 \sum_d\log X_d\le k\log W+O(k\log t),\qquad t=\log h . \qquad (1)
```

与 391 的区间对数长度之和仅差 $`O(k\log t)`$。这限制的是逐素数均匀估计能延伸的区间，不能用作 $`\log D_*`$ 的上界。

## 1. 统计同一阶上的不同值

固定复本原 $`d`$ 次根 $`z`$，写 $`r=\varphi(d)/2,\ x=z+z^{-1}`$。设全部合法扰动产生 $`V_d`$ 个不同的 $`P(x)`$。去掉固定项与公因子后，乘上 $`z-z^{-1}`$，由 [387](387-height-forge.md) 得

```math
 \sum_{j< k}r_j(z^{j+1}-z^{-j-1})=\sum_{a\bmod d} b_a z^a,
 \qquad b_{-a}=-b_a,\quad |b_a|\le C mW/d.
```

在 $`\mathbb R^d`$ 取反对称向量中只含本原频率的子空间 $`E`$，维数 $`r`$。正交投影 $`\pi b`$ 决定上式的值。它落在半径 $`CmW/\sqrt d`$ 的球内。

记循环移位为 $`S`$，反射为 $`J`$。整数矩阵

```math
 A=(I-J)\prod_{\ell\mid d,\ \ell\ {\rm prime}}(I-S^{d/\ell})
```

的像正是 $`E`$。后面的乘积消去所有非本原频率，在本原频率上可逆，再取反对称部分。因此 $`E`$ 有理，$`\pi\mathbb Z^d`$ 为格，对偶即 $`E\cap\mathbb Z^d`$（与每个投影坐标向量配对须为整数）。

从 $`A`$ 取 $`r`$ 个独立列，其体积至多为全部非零奇异值之积。后面的乘积在一对本原频率 $`\pm j`$ 上两个模相同，$`I-J`$ 在这对上奇异值为 2、0。故

```math
 \det(E\cap\mathbb Z^d)\le 2^r\prod_{\ell\mid d,\ \ell\ {\rm prime}}
 \ell^{r/(\ell-1)}.
```

这里对每个 $`\ell`$，单位指数模 $`\ell`$ 等重遍历非零类，所有 $`|1-e^{2\pi i a/\ell}|`$ 的乘积为 $`\ell`$，再对正负配对开平方。

对 $`E`$ 中的点逐坐标取整再投影，距离至多 $`\sqrt d/2`$。故上述球内的每个格点附上其 Voronoi 胞，只需把球半径增加 $`\sqrt d/2`$。用 $`r`$ 维单位球体积至多 $`(C/\sqrt r)^r`$，得到

```math
 \log V_d\le r\left(\log W+\log\frac{m}{\sqrt{dr}}+
 \sum_{\ell\mid d,\ \ell\ {\rm prime}}\frac{\log\ell}{\ell-1}+O(1)\right). \qquad (2)
```

## 2. 从值数到区间

由 [389](389-height-ash.md)，每个值在实圆分域上有非零整数范数，绝对值至多 $`(3T)^r`$。任一对应根命中都迫使该范数被 $`p`$ 整除。若 $`X_d>2\max(Y,\exp(d^{1/6}))`$，用 [390](390-height-gale.md) 的素数分布估计，在末半段上有

```math
 \frac{X_d}{4r}\le\sum_{\substack{X_d/2< p\le X_d\\p\equiv\pm1\bmod d}}\log p
 \le V_d r\log(3T).
```

模数至多是对数的六次方。因此总有 $`\log X_d\le\log V_d+O(t+d^{1/6})`$。误差加遍除数为 $`o(k)`$。

## 3. 阶的平均与适用边界

在 (2) 中 $`\log(d/r)=O(\log t)`$，素数和也是 $`O(\log t)`$，把 $`\ell\le t`$ 的部分用 Mertens 估计，其余至多 $`(\log d)/(t-1)`$。最后

```math
 \sum_{d\mid m}\varphi(d)\log(m/d)
 =m\sum_{\ell^a\parallel m,\ \ell\ {\rm prime}}(\log\ell)
 \sum_{j=1}^a\ell^{-j}\ll m\log t .
```

因 $`\ell^j\mid m/d`$ 的权重和恰为 $`m/\ell^j`$。合并得 (1)。

所以把 [390](390-height-gale.md) 的均匀主项逐素数延伸至 $`k\log T`$ 不可行。更大素数中若只有稀疏的一部分可命中，命中概率仍可能远大于均匀主项。另一个限制是频率的模长不含取整中心的相位。举例，给 [386](386-height-shell.md) 的系数抽象地赋值 $`c_1=\pm1`$，其余为零。则 [388](388-height-dawn.md) 的 $`u_i=\pm1/R`$，对全部扰动有 $`\log(N/T^k)=(\pm1+o(1))k/R`$，但所有投影频率的特征函数模长完全相同。这两组抽象系数没有宣称来自实际端点。下一步回到余因子的算术构造，保留正次数和中心、移位的区别。

Lean 核验了消因子、平方和、投影判等、有限覆盖求和与区间预算。格、奇异值、素数分布及渐近推论为纸面证明。
