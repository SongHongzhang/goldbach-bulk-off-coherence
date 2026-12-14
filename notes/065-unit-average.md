# 065 · 共同模数上的特征配对与反射

2026-12-14 · [题面](../README.md) · [前一篇](064-one-scale.md) · [Lean](../lean/UnitAverage.lean)

回到 [059](059-exterior.md) 的弧外项。若再扩大辅助弧，可能需要同时保留许多本原特征。[057](057-lifted-pairs.md) 对每一对分别取绝对值，本篇把完整系数同时写成同一个有限集合上关于 $`u\mapsto m-u`$ 的平均。随后可以直接对两组特征系数用平方和估计。

广义奇异级数的分母分解及单项上界已有文献结果，见 [Pintz 第 7 节，特别是式 (7.6)、(7.14)–(7.15)](https://arxiv.org/pdf/1804.05561#page=18) 及 [Bhowmik–Grimmelt 第 6 节](https://arxiv.org/pdf/2607.27282#page=23)。下面在 057 的共轭约定下给出推导，单独说明有限截断及共同模数上的估计。

## 1. 完整系数是单位类上的平均

设 $`n/2\le m\le3n`$ 为偶数，$`h=\log\log n`$。令 $`\chi,\psi`$ 为导子 $`d,f\le n^{1/8}`$ 的本原特征，允许导子 1。沿用 057 式 (1)，对 $`L=\mathrm{lcm}(d,f)`$ 的倍数 $`q`$ 定义

```math
 C_q=\frac{\tau(\overline{\chi_q})\tau(\overline{\psi_q})}
 {\varphi(q)^2}\sum_{a\bmod q}^{*}\chi(a)\psi(a)e(-ma/q).
```

其余 $`C_q=0`$。这里 $`\chi_q,\psi_q`$ 为诱导特征，星号表示单位类，$`\tau`$ 为 Gauss 和。置

```math
 \Omega_D(m)=\{u\bmod D:(u,D)=(m-u,D)=1\}.
```

对于任意 $`L\mid D`$，有绝对收敛的等式

```math
 \mathcal K_m(\chi,\psi):=\sum_{q\ge1}C_q
 =\mathfrak S(m)\frac1{|\Omega_D(m)|}
 \sum_{u\in\Omega_D(m)}\overline{\chi(u)\psi(m-u)}.
 \qquad (1)
```

因此 $`|\mathcal K_m|\le\mathfrak S(m)`$。特别地，若 $`L\mid m`$，则只有 $`\psi=\overline\chi`$ 时不为零，此时系数恰为 $`\chi(-1)\mathfrak S(m)`$。这个符号对非实特征同样成立。

## 2. 去掉外部素因子产生的相位

非零分母必为 $`q=Lr`$，其中 $`(r,L)=1`$ 且 $`r`$ 平方自由，见 057 第 1 节。对 $`(r,L)=1`$，有

```math
 C_{Lr}=C_L\,\frac{\mu(r)^2 c_r(m)}{\varphi(r)^2}.
 \qquad (2)
```

确实，由 [Montgomery–Vaughan 第 9 章定理 9.7 和 9.10](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/13.0_pp_282_325_Primitive_characters_and_Gauss_sums.pdf#page=8)，从 $`L`$ 到 $`Lr`$ 的两个 Gauss 和合计多出 $`\mu(r)^2\overline{\chi(r)\psi(r)}`$。用中国剩余定理拆开分子和，模 $`r`$ 部分是 Ramanujan 和 $`c_r(m)`$。模 $`L`$ 部分的指数为 $`e(-mar^{-1}/L)`$。将 $`a`$ 换成 $`ru`$ 后，多出的 $`\chi(r)\psi(r)`$ 正好抵消前面的相位。

令 $`\mathfrak S_D(m)`$ 为奇异级数在 $`p\mid D`$ 上的局部乘积。对 (2) 求和，得到

```math
 \mathcal K_m=C_L\,\mathfrak S(m)/\mathfrak S_L(m).
 \qquad (3)
```

绝对收敛性也由 (2) 得到，只有整除 $`m`$ 的有限多个素数需要单独处理。

现在对模 $`L`$ 的全部加法频率求和。设 $`F(u)=\overline{\chi_L(u)}`$、$`G(u)=\overline{\psi_L(u)}`$，在非单位上取零。整数频率 $`a`$ 的变换用正号指数。若 $`a/L`$ 约分后分母为 $`q`$，则 $`F`$ 的变换非零必须有 $`d\mid q`$。因为加法相位只依赖模 $`q`$ 的像，若特征不通过模 $`q`$ 的单位群，就会在每条纤维上相消。同样有 $`f\mid q`$。两端同时非零只可能 $`q=L`$。

所以变换相乘再取频率 $`m`$ 时，只有单位频率留下。对这些频率分别用单位换元把两个变换写成 Gauss 和。全体加法频率的正交性给出

```math
 \varphi(L)^2 C_L=L\sum_{u\bmod L}F(u)G(m-u).
 \qquad (4)
```

逐素数计数，$`p^a\parallel L`$ 时允许的类数为 $`p^{a-1}(p-1)`$ 或 $`p^{a-1}(p-2)`$，分别对应 $`p\mid m`$ 和 $`p\nmid m`$。因此 $`L|\Omega_L(m)|/\varphi(L)^2=\mathfrak S_L(m)`$。结合 (3)、(4) 得到 $`D=L`$ 的 (1)。若 $`L\mid D`$，从 $`\Omega_D(m)`$ 投影到 $`\Omega_L(m)`$ 的纤维等长，且因 $`m`$ 偶而非空。故允许改用任意这样的 $`D`$。

## 3. 有限截断与乘积导子

令 $`g`$ 为 $`\chi_L\psi_L`$ 的本原导子，$`b=L/(L,m)`$。当 $`C_L\ne0`$ 时，

```math
 g\mid b,\quad (g,b/g)=1,\quad \mu(b/g)^2=1,\qquad
 |C_L|=\frac{\sqrt{df}}{\varphi(L)}\frac{\sqrt g}{\varphi(b)} .
 \qquad (5)
```

为看出这一点，把分子和的加法相位约成 $`e(-m'a/b)`$，$`m'=m/(L,m)`$ 与 $`b`$ 互素。与上节相同，非零要求 $`g\mid b`$。除以 $`\varphi(L)`$ 后，得到模 $`b`$ 的单位类平均。用诱导 Gauss 和公式，其模长非零时为 $`\sqrt g/\varphi(b)`$，同时得到 (5) 的两个额外限制。另两个非零 Gauss 和的模长为 $`\sqrt d,\sqrt f`$。注意 (5) 只在非零时给出等式。

既然 $`\sqrt{df}/L=(d,f)/\sqrt{df}`$，在 057 第 1 节的绝对乘积估计中保留这个新因子，得

```math
 \sum_{q\ge1}|C_q|\ll
 h\,\frac{(d,f)}{\sqrt{df}}\,\frac{\sqrt g}{\varphi(b)}
 \ll_\epsilon h\,\frac{(d,f)}{\sqrt{df}}\, b^{-1/2+\epsilon}.
 \qquad (6)
```

后一式在非零时用 $`g\le b`$ 和 $`b/\varphi(b)\ll_\epsilon b^\epsilon`$。若 $`Q\ge L`$，则进一步有

```math
 \sum_{q>Q}|C_q|
 \ll h\,\frac{(d,f)}{\sqrt{df}}\,\frac{\sqrt g}{\varphi(b)}
 (Q/L)^{-1/h}.
 \qquad (7)
```

这只需在 (2) 的绝对和中插入 $`r^{1/h}(Q/L)^{-1/h}`$，所需的加权乘积界见 057 第 3 节。若 $`L`$ 很接近 $`Q`$，(7) 可能没有足够的节省。

## 4. 同时控制所有配对

取有限个不同的本原特征组成的集合 $`\mathcal X`$，令 $`D`$ 是它们全部导子的最小公倍数。对任意两组复数 $`x_\chi,y_\chi`$，有

```math
 \left|\sum_{\chi,\psi\in\mathcal X}
 x_\chi y_\psi\mathcal K_m(\chi,\psi)\right|
 \le\frac{mD}{\varphi(mD)}\|x\|_2\|y\|_2 .
 \qquad (8)
```

因为 (1) 在同一个 $`D`$ 下同时成立，左边等于

```math
 \frac{\mathfrak S(m)}{|\Omega_D(m)|}
 \left|\sum_{u\bmod D}
 \left(\sum_\chi x_\chi\overline{\chi_D(u)}\right)
 \left(\sum_\psi y_\psi\overline{\psi_D(m-u)}\right)\right|.
```

这里允许对全部 $`u`$ 求和，因为不合格的类至少有一端全为零。用 Cauchy–Schwarz，反射是置换，而不同本原特征提升到同一模数后仍然不同。因此单位群上的特征正交性给出两个平方和 $`\varphi(D)\|x\|_2^2`$ 与 $`\varphi(D)\|y\|_2^2`$。剩余因子为

```math
 \mathfrak S(m)\frac{\varphi(D)}{|\Omega_D(m)|}
 =\frac{mD}{\varphi(mD)}
 \prod_{p\nmid mD}\left(1-\frac1{(p-1)^2}\right).
```

这证明 (8)。若 $`|\mathcal X|\le(\log n)^A`$ 且单个导子不超过 $`n^{1/8}`$，则 $`\log(mD)\ll(\log n)^{A+1}`$，所以 (8) 的系数仅为 $`O_A(h)`$。这个估计保留所有交叉项。只取其中部分配对时，不能直接套用 (8)。

## 5. 核验范围

[UnitAverage.lean](../lean/UnitAverage.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/UnitAverage.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.UnitAverage.untwist | 在有限群上用一次换元消去两个乘法相位 |
| BOC.UnitAverage.invert、BOC.UnitAverage.reflection | 在 $`\mathbb Z/N\mathbb Z`$ 上由离散傅里叶反演得到反射卷积，变换符号与正文相反，换 $`a`$ 为 $`-a`$ 即一致 |
| BOC.UnitAverage.support、BOC.UnitAverage.bound | Dirichlet 特征乘积只在允许的类上求和，模长由这些类的个数控制 |
| BOC.UnitAverage.gram、BOC.UnitAverage.product | 模 $`N`$ 的特征平方和恒等式，及两组线性组合反射后乘积和的上界 |

导子约分、Gauss 和应用、欧拉乘积以及 (1)–(8) 的整合为纸面推导。下一步要检验怎样选截断，使保留的显著配对能同时延长到完整系数。原题仍缺弧外逐点下界及实零点限制。
