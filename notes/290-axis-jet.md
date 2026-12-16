# 290 · 从单端多项式到一次满行秩检验

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisJet.lean)

[288](288-axis-stair.md) 允许用固定截点近似每行移位数。[289](289-axis-sat.md) 的总高度界不足。现在直接在特征二构造一张矩阵。给出任意整数门槛，矩阵缺多少行秩，就等于截断有向差离门槛还差多少。构造矩阵只用单端多项式，证明秩公式时才引入配对数。

## 1. 把每个移位作为一次单根

沿用 [280](280-axis-frob.md) 的 $`P,m,L,N`$。取二次幂 $`q`$ 使 $`q-1>8n`$，在 $`K=\mathbb F_q`$ 中取本原元 $`\theta`$。写

```math
 f(X)=\prod_{p\in P}(X-\theta^{p-n/2}),
 \qquad g_\delta(X)=X^m f(\theta^\delta/X).
```

取移位集 $`S=\{\pm2^j:1\le j\le L\}`$。在 $`p`$ 对应的根处，$`g_\delta`$ 有零点恰当 $`n+\delta-p\in P`$，且必为单根。这由指数范围和各因子互异得到。令 $`k_p`$ 计所有命中移位，$`c_p`$ 为中心命中指示，$`r_n=\sum c_p`$。此处不用 280 的连续平方压缩，避免不可分重数。

取任意整数 $`t=u-v`$，其中 $`u=\max(t,0),v=\max(-t,0)`$。给定正整数 $`D`$，取

```math
 P_0=X^u f^D,\qquad G=X^u\prod_{\delta\in S}g_\delta .
```

模 $`P_0`$ 的乘法 $`U\mapsto GU`$ 之余核为 $`K[X]/(H_0)`$，其中

```math
 H_0=\gcd(P_0,G),\qquad
 \deg H_0=u+\sum_p\min(k_p,D). \qquad (1)
```

这是主理想相加。截断来自 $`f^D`$，在每个根的局部环相当于把局部变量的 $`D`$ 次幂置零。

## 2. 将中心根平移到不相交的位置

取 $`\lambda=\theta^{3n}`$，

```math
 Q=f(\lambda X)^N,\qquad Z=(1-g_0(\lambda X)^{q-1})^N\bmod Q .
```

$`Q`$ 的根非零且与 $`f`$ 不交，故与 $`P_0`$ 互素。对每个平移后的根，内层括号在命中中心时为 1，否则为 0。后者再取 $`N`$ 次幂即至少有 $`N`$ 重零点，无需对前者指定高阶系数。因此置 $`R=\gcd(Q,Z), C=Q/R`$，有

```math
 \deg C=Nr_n,\qquad
 \{ZV\bmod Q:\deg V<\deg Q\}
 =\{RA:\deg A<\deg C\}. \qquad (2)
```

右边是模 $`Q`$ 下 $`R`$ 生成的理想的标准代表。$`Z=0`$ 时也成立。以下次数限制始终包含零多项式。

## 3. 合成一个线性映射

记 $`K[X]_{< d}`$ 为次数严格小于 $`d`$ 的空间。输入 $`U,V,W`$ 的次数上限分别是 $`\deg P_0,\deg Q,v`$，都取严格小于。以幂基写出

```math
 \boxed{\mathcal T(U,V,W)=
 \big(GU+(ZV\bmod Q)+QW\big)\bmod P_0 .} \qquad (3)
```

取余顺序很重要。先除以 $`Q`$ 取代表，最后才对 $`P_0`$ 取余。矩阵的行数为 $`Dm+u`$。在 (1) 的余核中，后两项由 (2) 恰好给出

```math
 R(A+CW)\bmod H_0,\qquad
 A+CW\in K[X]_{< Nr_n+v}.
```

多项式除法表明括号遍历所写的整个空间。$`R`$ 与 $`H_0`$ 互素，乘以 $`R`$ 是可逆的。因而这一步的秩正是空间维数和 $`\deg H_0`$ 中较小者。相减得到

```math
 \boxed{\deg P_0-\mathrm{rank}_K\mathcal T
 =\max(0,t-b_D),\qquad
 b_D=Nr_n-\sum_p\min(k_p,D).} \qquad (4)
```

在 $`t<0`$ 时不能直接舍掉 $`QW`$。这些附加列正好给出允许的亏量。

## 4. 所需的秩下界

原差 $`b=Nr_n-\sum_p k_p`$。由 [281 第 3 节](281-axis-quot.md)，对与 $`n,D`$ 无关的 $`C_1`$ 有

```math
 0\le b_D-b\le D^{-1}\sum_p k_p^2\le C_1 U_0/D.
```

沿用 [288 式 (2)](288-axis-stair.md) 的符号，固定 $`\eta>0`$，取固定 $`D>2C_1/\eta`$ 和

```math
 t=\left\lceil U_0(s_n-\overline s-\Delta(n)-1/1152+\eta)\right\rceil .
```

只需对每个充分大的偶数独立证明

```math
 \boxed{\deg P_0-\mathrm{rank}_K\mathcal T=o(m).} \qquad (5)
```

事实上 $`m\asymp U_0`$，由 (4) 得 $`b\ge t-\eta U_0/2-o(U_0)`$，再由 [275](275-axis-error.md)、[233 式 (3)](233-pair-mean.md) 即可。更强的满行秩也够。这里的 $`o(m)`$ 按素数个数计，未按可能较大的总行数放宽。

下一步检验能否用运算次数少的多项式关系限制左核，同时绕过直接计算 (1) 和 (2) 两个最大公因式的次数。只写出它们的次数差仍是同一个配对问题。

[AxisJet.lean](../lean/AxisJet.lean) 严格核验九条声明，限标准三公理子集。包括有限域指示的幂运算、两项合并、多项式除法、互素乘法在次数界下的满射与单射步骤、门槛及截断估计。根的计数、整张矩阵秩及原题归约为纸面证明。(5) 与原题未证。
