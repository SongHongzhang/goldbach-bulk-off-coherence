# 426 · 按移位分组，把阶数降到素数行数的量级

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightQuail.lean)

[425](425-height-puffin.md) 的读数精确，但每个大端都要复制整套小端标签。改成一边一套标签后，仍在素数 5 处、距离和尺度均为 1，只读一次。对任意固定精度 $`\eta>0`$，下文的矩阵阶数为 $`O_\eta(n/\log n)`$，有向误差落在 $`[0,\eta]`$ 内。矩阵的非恒定部分只用零一配对表，**不需要把配对数预先填入矩阵**。代价是放弃所有实奇异值都相等的要求。

## 1. 一条边给一个核方向

令 $`H=\log n`$，大端素数集 $`P`$、小端素数集 $`S`$、移位和数集 $`V`$ 同 [409](409-height-reef.md)。记 $`N=|V|\asymp H,\ d=|P|+|S|`$。中心用矩形表

```math
 C_{pq}={\bf1}_{p+q=n},\qquad p\in P,\quad q\in S.
```

它是部分匹配，模 5 秩等于中心边数 $`c`$。给定一个固定正整数 $`B`$，将 $`V`$ 分成大小相差至多一的 $`B`$ 组 $`V_i`$，分法任意。令

```math
 X_i(p,q)={\bf1}_{p+q\in V_i},\qquad
 A_i=\begin{pmatrix}I&X_i\\X_i^{\mathsf T}&I\end{pmatrix},\qquad
 r_i=\dim_{\mathbb F_5}\ker A_i.
```

把不同组的边数记为 $`k_i`$，置 $`k=\sum k_i,\ r=\sum r_i`$。核向量满足 $`y=-X_i^{\mathsf T}x,\ x=X_iX_i^{\mathsf T}x`$，所以 $`r_i\le\mathrm{rank}(X_i)\le k_i`$。另一方面，每条两端度数都为 1 的边给一个独立的核向量。因此

```math
 0\le k-r\le \sum_i\sum_{a\in P\sqcup S}d_i(a)(d_i(a)-1), \qquad (1)
```

其中 $`d_i(a)`$ 是该组内的度数。右边对度数至少为 2 的点至少支付了全部关联边数。

## 2. 不需要随机分组

由 [410 式 (1)](410-height-flute.md) 和 Cauchy，$`k\ll n/H`$。再用 [106 第 3 节](106-critical-band.md) 的三素数筛及式 (4) 的六次矩，得到

```math
 k-r\ll\frac{n}{H\sqrt B}+o(n/H). \qquad (2)
```

具体地，先排除大端超过 $`n`$ 或小端不超过 $`n^{1/3}`$ 的边。至多 $`O(N(\sqrt n+n^{1/3}))`$ 条，每条至多影响 $`4N`$ 个有序冲突。余下的同组异移位 $`u,v`$ 若共享一端 $`a`$，就要求 $`a,u-a,v-a`$ 都是高素数，两个端点方向都适用同一上界。每对贡献至多

```math
 O(nH^{-3}) f(u) f(v) f(u-v),\qquad
 f(t)=\prod_{\ell\mid t,\ \ell\ {\rm prime}}(1-1/\ell)^{-3}.
```

在全部有序异移位对上，三因子乘积的平方和由 Hölder 及上述六次矩控制为 $`O(N^2)`$。同组有序异移位对数至多 $`N^2/B`$，再用 Cauchy 即得 (2)，常数独立于固定的 $`B`$。这里先估计同组总量，未假设每个移位单独有统一常数的筛界。

## 3. 单张整矩阵的局部值

任意 $`a\times b`$ 整矩阵 $`Z`$，取

```math
 U(Z)=\begin{pmatrix}5I_a&Z\\0&5I_b\end{pmatrix}.
```

记 $`t=1/5,\ g=(1-t)^2=16/25`$，$`P_1`$ 为 [12 月 14 日稿两点局部值](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 在 5 处的取值。则

```math
 e^{P_1(U(Z))}=(a+b)t+g\,\mathrm{rank}_{\mathbb F_5}(Z).
```

事实上 $`25U(Z)^{-1}`$ 整，故 Smith 指数只可能为 0、1、2。指数 0 的个数是模 5 秩，行列式迫使指数 2 的个数与之相同。没有其他有限处的损失。

固定正整数 $`D`$，取 $`b`$ 最小使 $`5^b\ge DN`$，$`a=\lfloor5^b/N\rfloor`$。现在 $`D\le a<5D`$，且 $`0\le1-aN/5^b\le1/D`$。定义

```math
 M=U(C)\ \oplus\ \bigoplus_{i=1}^B (5^b U(A_i))^{\oplus a},\qquad
 L_0=dt+\frac{aB}{5^b}(2dt+gd).
```

局部值取指数后，直和化为相加，乘 $`5^b`$ 化为乘 $`5^{-b}`$。所以

```math
 W=\frac{2H^2}{ng}(e^{P_1(M)}-L_0)
   =\frac{2H^2}{n}\left(c-\frac{a}{5^b}r\right).
```

阶数 $`(1+2aB)d`$，元素绝对值 $`O_D(H)`$。只用一套中心标签，固定次数复制各组的两端标签。对数幂大小的系数调节的是移位权重，因此取整误差乘在 $`r`$ 上，避开了中心配对可能额外增长的因子。

## 4. 哪个方向足够

令 $`Z_*=(2H^2/n)(c-k/N)`$。由 (1)、(2)，

```math
 0\le W-Z_*\le\frac{2H^2}{nN}\left(k-r+\frac{k}{D}\right)
 \ll B^{-1/2}+D^{-1}+o(1).
```

故可先取充分大的固定 $`B,D`$，再对所有充分大偶数保证 $`W-Z_*\le\eta`$。这是存在性结论，未指定筛界中的数值常数。由 [409](409-height-reef.md) 的截断和换权，$`J(n)/n=Z_*-\Delta M(n)/n+o(1)`$。取 $`\eta=1/4608`$，另留 $`1/4608`$ 给渐近误差，只须逐个充分大偶数证明

```math
 \boxed{W\ge\Delta M(n)/n-1/2304.}\qquad (3)
```

不能省去误差预算，核维数低估移位边数会把 $`W`$ 推高。矩阵相对精度已从 [425](425-height-puffin.md) 的约 $`1/n`$ 放宽至约 $`1/H`$，仍缺 (3)。下一步检查能否通过不同的整矩阵安排，把这个归一化读数的常量背景再降一个对数因子。

Lean 核验核方程、孤立边、度数和界、局部值权重、误差方向及常数合并。图上的维数分析、筛法、Smith 因子和渐近归约是纸面证明。
