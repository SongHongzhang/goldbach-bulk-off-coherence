# 121 · 移位主弧在高分母上的衰减

2026-12-14 · [题面](../README.md) · [移位平均](108-split-spectrum.md) · [中心基](117-center-model.md) · [真实配对](120-reciprocal.md) · [Lean](../lean/ShiftTail.lean)

沿用 120 的 $`H,h,Q,L,D,J`$，取 $`Y=\log Q`$。以 $`\Pi_R`$ 表示保留 $`d\le R`$ 的坐标投影。下面给出移位主弧 $`K_s`$ 在中心基上的一个纸面近似。对每个 $`p\le Q`$ 独立抽取均匀单位类 $`X_p,Y_p`$，以 $`X,Y'`$ 表示这两族变量。固定实际移位 $`s`$，定义

```math
 \langle f,T_s g\rangle=
 \mathbb E_{X,Y'}\overline{f(X)}g(Y')
 \prod_{p\le Q} p\,\mathbf1_{X_p+Y_p=n+s\bmod p}.
```

两端只观察 $`p\nmid n`$ 时是否命中 $`n\bmod p`$。此空间的正交归一基是所有 $`e_d`$，其中 $`d`$ 遍历由这些素数组成的平方自由数，允许超过 $`Q`$。记 $`T=\mathbb E_s T_s`$。对任意固定 $`0<\epsilon<1`$，所有充分大的偶数和 $`3\le R\le Q`$，有

```math
 \begin{aligned}
 \|J^*K_sJ-\Pi_Q T\Pi_Q\|&\ll_\epsilon Y^{-1+\epsilon},\\[3pt]
 \|T(1-\Pi_R)\|+\|J^*K_sJ(1-\Pi_R)\|&\ll_\epsilon(\log R)^{-1+\epsilon}.
 \end{aligned}\qquad (1)
```

这里把 $`J`$ 的额外列补零。移位主弧本身已包含移位平均，$`T_s`$ 则只用一次移位。证明不需要第 113 篇控制全空间范数的外部输入。

## 1. 一个素数的矩阵

设 $`c=n+s`$。写 $`P`$ 为局部常数投影，$`T_p`$ 为上面定义中的一个因子。它的左上元是

```math
 a_p=\begin{cases}
 p/(p-1)&p\mid c,\\[3pt]
 1-1/(p-1)^2&p\nmid c .
 \end{cases}
```

若 $`p\mid n`$ 只有这一项。否则令 $`m=p-2,\ z=m^{-1/2}`$。在基 $`1,e_p`$ 上，$`p\mid c`$ 时有 $`T_p=a_p\,\mathrm{diag}(1,-1/m)`$。这是因为两端边缘分布均匀，且不可能同时命中。若 $`p\nmid c`$，则

```math
 T_p=a_p
 \begin{pmatrix}
 1&-z^3\\[3pt]
 -z^3&-(m+2)/m^2+(1+1/m)^2\mathbf1_{p\mid n-s}
 \end{pmatrix}.
```

事实上，条件于配对，两端命中概率各为 $`1/m`$，同时命中的概率为 $`\mathbf1_{p\mid n-s}/m`$。代入 $`e_p=z(1-(m+1)\mathbf1_{X_p=n})`$ 即得。

## 2. 大公因数迫使指数分开

逐元取绝对值，令 $`A_p=P+|T_p-P|`$，$`A_s=\bigotimes A_p`$，以及

```math
 V(s)=\prod_{p\le Q,\ p\mid(n+s)(n-s)}(1-1/p)^{-1}.
```

由 [108 第 1 节](108-split-spectrum.md) 的尾估计，$`\mathbb E_s V(s)^k\ll_k1`$ 对每个固定正整数 $`k`$ 成立。对任意基指标 $`d`$，有

```math
 \sum_e (A_s)_{de}\max(1,(e/d)^{1/4})
 \ll V(s)\left(\frac{d}{(d,n-s)}\right)^{-1/2} .\qquad (2)
```

将最大值放到每个素数内。若 $`p\nmid d`$，行和至多 $`1+O(p^{-5/4})`$ 乘 $`p\mid c`$ 时的 $`(1-1/p)^{-1}`$。若 $`p\mid d`$ 且 $`p\mid n-s`$，行和是 $`1+1/p+O(p^{-3/2})`$。其余 $`p\mid d`$ 的行和为 $`O(1/p)`$，对充分大的素数至多 $`p^{-1/2}`$，有限个例外合并为常数。

若 $`(d,n-s)\le d^{3/4}`$，(2) 已省下 $`d^{1/8}`$。对同号且指数 $`i<j`$ 的两个例外移位，两个公因数的最小公倍数整除 $`d`$，故其最大公因数 $`g>\sqrt d`$。因 $`d`$ 为奇数，$`g\mid 2^{j-i}-1`$，于是 $`j-i>\frac12\log_2 d`$。所以例外比例至多 $`O(1/\log(2d)+1/L)`$，包括 $`d=1`$ 时的平凡界。用 Hölder，得

```math
 \mathbb E_s\sum_e(A_s)_{de}
 \ll_\epsilon (\log(2d))^{-1+\epsilon}+L^{-1+\epsilon}.\qquad (3)
```

对两端都大于 $`\sqrt R`$ 的部分按对称行和估计。若一端至多 $`\sqrt R`$、另一端大于 $`R`$，(2) 在小端给出平均行和 $`O(R^{-1/8})`$，大端有常数界。用 Schur 检验即得 (1) 中关于 $`T`$ 的结论，因为 $`|T_s|\le A_s`$ 逐元成立。

## 3. 主弧的分母截断

在 $`T_s`$ 的每个因子写 $`P+(T_p-P)`$，把展开中选择第二项的素数乘积记为 $`q`$。按 [115 第 1 节](115-center-moment.md) 与 117 第 2 节，在 $`J^*K_sJ`$ 的两端分别用 Siegel–Walfisz 和分部求和。两端所需模数至多 $`Q^2`$，基函数至多 $`\sqrt Q`$，故每个矩阵元误差可取 $`O(H^{-10})`$。含高次素数幂的分母在最高一层提升上均值为零。其余正好是上述展开保留 $`q\le Q`$，每项再乘

```math
 I_{q,s}=\int_{-Q/q}^{Q/q}
 \left(\int_0^1 e(tv)\,dt\right)^2 e(-(1+s/n)v)\,dv .
```

全轴积分为 $`1-|s|/n`$，尾为 $`O(q/Q)`$。把 $`q>Q`$ 的乘子定义为零，则全部 $`q`$ 上 $`|1-I_{q,s}|\ll\log(2q)/Y`$。

固定 $`d\le Q`$，在逐项绝对行和中把 $`\log q`$ 拆成标记一个素数的和。$`p\mid d`$ 的部分至多多付 $`\log d`$。当 $`p\nmid d`$，必须选 $`T_p-P`$，局部行和至多 $`C(p^{-3/2}+\mathbf1_{p\mid c}/p)`$，原行和至少为 1。因此总误差行和除去小模数误差后至多

```math
 \frac C Y\mathbb E_s\left[
 \log(2d)\sum_e(A_s)_{de}
 + V(s)\sum_{p\le Q,\ p\mid c}\frac{\log p}{p}
 \right].
```

第一项由 (3) 给出 $`O_\epsilon(Y^\epsilon)`$ 的括号内贡献。第二项在括号内有界。对奇素数写 $`r_p`$ 为 2 的阶，Cauchy 给出 $`\mathbb E_s V(s)\mathbf1_{p\mid c}\ll r_p^{-1/2}+L^{-1/2}`$。由 108 的 $`\sum_{p>Z}1/(p r_p)\ll Z^{-1/3}`$，逐个二进区间用 Cauchy，$`\sum_{p>2}(\log p)/(p\sqrt{r_p})`$ 收敛。剩下的 $`O(Y/\sqrt L)`$ 也有界。再用对称性即得 (1) 的第一行，第二行随之成立。

## 4. 核验范围

[ShiftTail.lean](../lean/ShiftTail.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.ShiftTail.one、both 核验局部矩公式，overlap、distance 核验两公因数的重叠与指数间距。其余为纸面证明。

对真实移位 $`D`$，非负筛不能在局部矩阵中保留每个有符号的抵消。下一步检验能否只用正测度支配，控制 $`J^*DJ`$ 的奇异值，同时允许奇异向量随 $`n`$ 改变。常数方向上的差仍无所需符号。
