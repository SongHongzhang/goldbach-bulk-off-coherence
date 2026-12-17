# 627 · 把移位预置成一个置换，局部秩之和只需减去左端总量

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightSnowcock.lean)

取 [626](626-height-grosbeak.md) 的 $`d=8X`$、循环反射、行素数集 $`\mathcal P=(Y,3X]\cap\mathbb P`$、$`\Omega=\prod_{p\in\mathcal P}p`$ 与 $`A(x)`$。定义

```math
 K=\prod_x A(x),\qquad I_p(x)=[p\mid A(x)],\qquad
 w_p(y)=|D'(y)|_p^\lambda .
```

**纸面定理。** 有一个固定置换 $`\rho`$ 和一组固定的素数初段乘积 $`C(y)\mid\Omega`$，定义

```math
 M_n=\bigoplus_{j=1}^2 L_j\Pi_n R_j,\quad
 \Pi_n(x,y)=[x+y=n],\quad
 (L_1,L_2)=\left(\frac{\Omega}{A(\rho x)},\frac{\Omega}{A(x)}\right),\quad
 (R_1,R_2)=\left(\frac{\Omega}{C(y)},C(y)\right).
```

各端函数表示对角矩阵。记 $`r_p(n)`$ 为这个整数矩阵模 $`p`$ 的秩。对同一尺度所有实际中心同时有

```math
 \boxed{\frac{J(n)}n=\mathfrak S(n)-a_0(n)
 +\frac Hn\left(\sum_{p\in\mathcal P}(\log p) r_p(n)-\log K\right)+o(1).} \qquad (1)
```

这里 $`\log K\le3XH_0`$，而 626 的局部值指数之和可包含数量级大得多的公共项。也可把秩换为距离一、尺度四的局部值指数。矩阵两块可逆，$`|\det M_n|=\Omega^{3d}/K^2`$，数值不依赖 $`n`$。整数的位数是本构造的代价。

## 1. 在同一个位置保留方向

由 626，将每条移位的左端改写成 $`x+s`$。记 $`\mathbb A_s`$ 为所有指定正负幂移位的等权平均，在 $`[X,2X)`$ 上清单固定。对 $`y=n-x`$ 得

```math
 \mathcal D_n\mathcal L
 =H\sum_{x,p}(\log p)(\mathbb A_s I_p(x+s)-I_p(x)) w_p(y)+o(X).
```

实际前因子还有 $`1-p^{-\lambda}`$，同 626 可一致去掉。这里的方向来自局部值中的减号。先固定 $`p,y`$ 再平均，没有把两个不同位置的边际相乘。

将循环群分成连续块，长度介于 $`X^{3/4}`$ 与 $`2X^{3/4}`$，不足一块并入末块。各块独立均匀选一个 $`s`$，在块内循环平移 $`s`$，得到真正的置换 $`\rho`$。因 $`|s|\ll\sqrt X`$，与全局平移有别的位置至多 $`O(X^{3/4})`$。对每个 $`x`$，

```math
 \sum_p(\log p) I_p(x)=\log A(x)\le H_0.
```

所以边界期望误差为 $`O(X^{3/4}H^2)`$。改变一个块的选择只影响 $`O(X^{3/4}H^2)`$。由独立有界差估计，偏离期望超过 $`X^{9/10}`$ 的概率至多 $`2\exp(-cX^{1/20}/H^4)`$，对至多 $`2X`$ 个中心取并仍趋零。固定一个处处成功的置换。置换保证每一个 $`I_p`$ 的总数都严格未变。

## 2. 右端只取一个截点

对固定 $`y`$，$`w_p(y)`$ 随 $`p`$ 非增。625 中的非零列给 $`p`$ 的非正固定次幂，626 补的列或者仍如此，或者在初段 $`\mathcal J`$ 为一、其后为负幂。故在每个 $`y`$ 独立取一个均匀 $`t_y\in(0,1)`$，令

```math
 C(y)=\prod_{p:w_p(y)\ge t_y}p,\qquad J_p(y)=[p\mid C(y)].
```

空积取一。$`\mathbb E J_p(y)=w_p(y)`$。一次换阈值对给定中心只有一处 $`x`$ 受影响，总代价至多 $`2HH_0`$。同样的有界差和取并给出一组同时适用的截点，使

```math
 \mathcal D_n\mathcal L
 =H\sum_{x,p}(\log p)(I_p(\rho x)-I_p(x))J_p(n-x)+o(X).
```

不同素数的选择不独立，也不需要独立。每个端点只需存一个初段的末位。

## 3. 两块的秩与小因子

第一块的非零模 $`p`$ 项数为 $`\sum_x I_p(\rho x)J_p(n-x)`$，第二块为 $`\sum_x I_p(x)(1-J_p(n-x))`$。各自是匹配，故相加即秩。减去 $`N_p=\sum_x I_p(x)`$ 得到所需带号和。又 $`\sum_p(\log p)N_p=\log K`$，这就证明 (1)。用 [623 的局部直和公式](623-height-greenfinch.md)，尺度四的指数与秩之差介于零和 $`2dp^{-4}`$ 之间。乘权加总至多 $`O(Hd(\log Y)/Y^3)=o(X)`$，同样足够。

精确地说，记 $`Z_n=\prod_p p^{r_p(n)}`$。则

```math
 \boxed{\frac{Z_n}{K}=
 \prod_x\frac{\gcd(A(\rho x),C(n-x))}{\gcd(A(x),C(n-x))}.} \qquad (2)
```

因此即使不生成大整数，按截点只保留 $`A`$ 中相应的素因子也能计算。若对所有大偶数能独立证明

```math
 \log(Z_n/K)\ge-\frac nH\left(\mathfrak S(n)-a_0(n)+1/2304\right),
```

则由 (1) 足够。仍没有这个方向。下一步把 (2) 按 $`\rho`$ 的循环逐段相消，检验能否仅靠真实标记与截点的局部变化控制下行损失。

Lean 核互补选择、方向、整数除法、指数、块估计与预算。矩阵秩、同时集中和解析归约是纸面证明。
