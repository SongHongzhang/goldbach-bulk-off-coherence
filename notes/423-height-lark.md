# 423 · 分圆素元处所有同阶子式的赋值

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightLark.lean)

将实际输入放回 [422](422-height-finch.md) 的相邻频率矩阵。下面的赋值公式对除去对数幂个例外以外的所有大带素数成立，**每一组互异的行、列同时成立**。

## 1. 卷积的方向

沿用 [421](421-height-lynx.md) 的记号。令 $`\zeta=e(1/p),\ \pi=\zeta-1`$，在 $`\mathbb Q(\zeta)`$ 取 $`v(\pi)=1`$。由 $`\Phi_p(1+Z)`$ 的 Eisenstein 性，剩余域为 $`\mathbb F_p`$，$`v(p)=p-1`$。令

```math
 X(Z)=\sum_q\lfloor n^2\log q\rfloor Z^q,\qquad Y(Z)=NZ^n-\sum_{w\in V}Z^w.
```

用 $`C_X(i,j)=X_{i-j}`$ 表示对指数模 $`p`$ 合并系数后的循环卷积，$`C_Y`$ 同理。记 $`f_h(i)=\zeta^{ih}`$。由 $`U_p=-U_p`$ 得 $`pP_p=\sum_{h\in U_p} f_hf_h^*`$。置 $`A=\{h:h,h+1\in U_p\}`$，则

```math
 M=C_X(pP_pD_pP_p)C_Y
 =\sum_{h\in A} f_{h+1}f_h^* X(\zeta^{-h-1})Y(\zeta^{-h}).
```

两处负号来自 $`C_Xf_a=X(\zeta^{-a})f_a`$ 和 $`f_h^*C_Y=Y(\zeta^{-h})f_h^*`$。取 $`B_2=\sum_{j=1}^L4^j`$。写 $`b(t)=t(t-1)/2`$，将 $`Y`$ 中的两个移位配对。常数项、一次项相消，二次项由

```math
 2b(-hn)-b(-h(n+a))-b(-h(n-a))=-h^2a^2
```

得到 $`Y(\zeta^{-h})\equiv -h^2 B_2\pi^2\bmod\pi^3`$。这里用整指数的二项式展开，负指数也成立。又 $`X(\zeta^{-h-1})\equiv X(1)\bmod\pi`$，两个正整数 $`X(1)< n^4,\ B_2\ll n`$ 全带共用，只有有界多个大带素数能整除它们。

## 2. 两个行列式的首项

设 $`1\le r\le |A|`$，$`I,J`$ 分别为任取的 $`r`$ 个互异行标和列标。令 $`a=r(r-1)/2,\ F_r=\prod_{k=0}^{r-1}k!`$，写 $`\Delta(t)=\prod_{i< j}(t_j-t_i)`$。对任意同长度指标列 $`t`$，

```math
 \pi^{-a}\det(\zeta^{I_i t_j})\equiv\Delta(I)\Delta(t)/F_r\pmod\pi.
```

取 $`I_i`$ 的非负代表元，按 $`z_j=\zeta^{t_j}-1`$ 展开 $`(1+z_j)^{I_i}`$。两列选同一次幂时为零，最小可能总次数为 $`a`$，对应幂次为 $`0,\ldots,r-1`$。这一部分是 $`\det(\binom{I_i}{k})\Delta(z)`$，二项式多项式换基的对角元是 $`1/k!`$。最后 $`z_j/\pi\equiv t_j`$。可对照[素阶 Fourier 子式非零证明](https://arxiv.org/pdf/math/0308286#page=3)。

在 $`M_{I,J}`$ 上应用 Cauchy–Binet。对同一频率子集 $`S`$，左边用 $`t=S+1`$，右边转置后用 $`t=-S`$。于是

```math
 \pi^{-2a-2r}\det M_{I,J}\equiv (-1)^a\frac{\Delta(I)\Delta(J)}{F_r^2}
 (-X(1)B_2)^r\sum_{\substack{S\subseteq A\\|S|=r}}\Delta(S)^2\prod_{h\in S}h^2\pmod\pi . \qquad (1)
```

去掉两侧卷积时，删去指数中的 $`2r`$、外部的 $`(-X(1)B_2)^r`$ 和内部的 $`\prod h^2`$。同样的论证适用于任意共同平移 $`f_{h+1}\to f_{h+c}`$，只须重新确定实际起点集合。

## 3. 一次排除所有例外

把 $`U_p`$ 写成 [420 表](420-height-dove.md) 的有理数 $`\pm m/d`$。分母至多 $`Q`$，分子绝对值至多 $`Q+31`$。判别相邻关系时，清分母后的差是 $`O(Q^2)`$，远小于 $`p`$。故在有理数上直接取相差 1 的起点即可。随 $`p`$ 增大，各分母只退出一次，故只有 $`O(Q)`$ 种起点集合。

对每个非空集合、每个可行的 $`r`$，式 (1) 内和的有理版本严格为正，因为每项都是非零平方。取 $`D=Q!`$，有卷积时乘 $`D^{r(r+1)}`$、无卷积时乘 $`D^{r(r-1)}`$ 后皆为正整数，每个差只须乘一次 $`D`$。由 $`|A|\le12Q`$，项数不超过 $`2^{12Q}`$，各整数的对数均为 $`O(Q^3\log(2Q))`$。全部整数的乘积至多有 $`O(Q^5\log(2Q))`$ 个不同素因子。排除这些因子及第 1 节的例外后，式 (1) 右边必为单位。实数正性在这里仅用于保证整数非零。

因此 $`v(\det M_{I,J})=r(r+1)`$，无卷积为 $`r(r-1)`$。空集合给零矩阵。若起点集合来自对数幂种有理集合、大小和分子分母均为对数幂且不含零，同理仍只排除对数幂个素数，可改用所有分母之积。

## 4. 两点局部值

令 $`m=|A|>0`$。按子式理想相邻两阶的差，非零 Smith 指数依次是 $`2,4,\ldots,2m`$。无卷积时为 $`0,2,\ldots,2m-2`$。按 [12 月 14 日稿两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，距离一、尺度 $`\lambda`$ 时，加入卷积只使这个位置的局部值下降 $`2\lambda\log p/(p-1)`$，与小端素数的分布无关。

这项计算没有比较其他素理想，也未保留除去最低幂后的单位。下一步保持两端实际输入，考察能否在维持这些局部数据的同时改变 [421 式 (2)](421-height-lynx.md) 的方向。

Lean 核验配对二次项及求和、差的符号、正平方和与清分母、非零外因子、指数运算和有理相邻关系。分圆局部计算、行列式展开与例外计数是纸面证明。
