# 040 · 冻结不等式对偶实特征的限制

2026-12-14 · [题面](../README.md) · [前一篇](039-arc-residue.md) · [Lean](../lean/EvenBias.lean)

[020](020-odd-bias.md) 用和数是导子的倍数时的反射，得到了奇实特征的必要条件。对偶实特征，这个反射保留符号。[039 式 (1)](039-arc-residue.md) 提示改用**少除一个素因子的倍数**。下文直接从冻结不等式推导必要条件，不使用 039 式 (2) 中尚未证明的积分估计。

## 1. 结论

假设冻结命题成立。若 $`\chi`$ 为导子 $`q`$ 充分大的偶实本原特征，且 $`p\mid q`$ 为表中某个素数，则

```math
 \boxed{\quad L(\beta,\chi)\ne0\quad
   (1-\varepsilon_p/\log q\le\beta<1,\quad\beta\in\mathbb R).\quad}
 \qquad (1)
```

| $`p`$ | 2 | 3 | 5 | 7 | 11 |
| --- | --- | --- | --- | --- | --- |
| $`\varepsilon_p`$ | $`1/30`$ | $`1/30`$ | $`1/1000`$ | $`1/5000`$ | $`1/100000`$ |

若多个素数可用，取表中对应常数的最大值。这个蕴含尚未给出无条件的零点排除，也没有断言这些零点存在。

## 2. 改变和数的同余条件

设

```math
 d=\mathrm{lcm}\left(q,\prod_{\ell\le\sqrt{\log q}}\ell\right),
 \qquad \mathcal N_p=\{n\ge1:d/p\mid n,\ d\nmid n\}.
```

乘积取素数。$`d=q^{1+o(1)}`$，$`d/\varphi(d)\to\infty`$。奇素数 $`p\mid q`$ 在 $`d`$ 中指数为 1，因为实特征在模 $`p^a`$ 到模 $`p`$ 的单位群映射的奇数阶核上平凡。若 $`p=2`$，则 $`4\mid q`$，否则本原性不成立。因此 $`\mathcal N_p`$ 全由偶数组成，在模 $`d`$ 下占 $`r=p-1`$ 个类。定义

```math
 k=\begin{cases}1&p=2,\\[2pt]p-2&p>2.\end{cases}
```

对每个 $`n\in\mathcal N_p`$，有

```math
 \mathfrak S(n)\ge (1-o(1))\frac{k}{r}\frac d{\varphi(d)} .
```

确实，所有 $`d`$ 的素因子中仅可能缺失奇素数 $`p`$，相应局部因子从 $`p/(p-1)`$ 变成 $`1-1/(p-1)^2`$，两者之比为 $`(p-2)/(p-1)`$。其余不整除 $`d`$ 的素数全部趋于无穷，对下界的乘积损失为 $`o(1)`$。

写 $`\mathcal F`$ 为违反冻结下界的偶数集，$`R(n)=\sum_{a+b=n}\log a\log b`$ 只计有序素数对。由 [008](008-divisors.md) 的中心主弧保留比例和 [020 第 2 节](020-odd-bias.md) 的非负移位计数，对充分大的 $`q`$ 一致有

```math
 n\in\mathcal N_p\setminus\mathcal F
 \quad\Longrightarrow\quad
 R(n)\ge 0.905\, n \frac{k}{r}\frac d{\varphi(d)} .
 \qquad (2)
```

这里移位主弧和允许的负误差均为 $`O(n)`$。常数有严格余量，$`e^{-\gamma}(3-2\log2)>0.905`$。例如 $`\gamma\le\sum_{j=1}^{1024}1/j-10\log2<0.578`$，再用 $`0.69314<\log2<0.6932`$ 和 $`e^{-0.578}`$ 的五次泰勒下界即可。对数界可由 $`\log2=2\sum_{j\ge0}3^{-2j-1}/(2j+1)`$ 取前六项并用几何级数界余尾。

## 3. 每个单位类有多少同号伙伴

在模 $`d`$ 的单位类中连有向边 $`a\to b`$，条件为 $`a+b\bmod d`$ 属于 $`\mathcal N_p`$ 所占的类。这一关系对称，允许自环。每行有 $`k`$ 个伙伴，且恰有

```math
 j=(k-1)/2\quad\text{个同号伙伴},\qquad
 k-j=(k+1)/2\quad\text{个异号伙伴}.
 \qquad (3)
```

符号由从模 $`q`$ 拉回的 $`\chi`$ 决定。

- 若 $`p=2`$，唯一伙伴 $`b=d/2-a\equiv-a(1+d/2)\pmod d`$。因 $`d/q`$ 为奇数，$`1+d/2`$ 在模 $`q`$ 下等于 $`1+q/2`$。它生成从模 $`q`$ 到模 $`q/2`$ 的单位群映射的二阶核，本原性要求其特征值为 $`-1`$。又 $`\chi(-a)=\chi(a)`$，故此边异号。
- 若 $`p`$ 为奇素数，模 $`d/p`$ 处要求 $`b=-a`$，模 $`p`$ 处可取除 $`-a`$ 外的任一单位。局部实特征非平凡，故在全部 $`p-1`$ 个单位上两种符号各占一半。若补回 $`b=-a\bmod d`$，这条边同号。去掉它就得到 (3)。

例如 $`p=3`$ 时，两种非零和数余类要一起使用。每个单位类在两者中恰有一个可配的伙伴，且符号相反。

## 4. 用配对质量限制正号素数

固定 $`u>1`$，取 $`X=q^u`$，定义

```math
 \begin{aligned}
 w_a&=\sum_{\ell\equiv a\bmod d}\log\ell\,e^{-\ell/X},\qquad
 B_q(u)=\frac1X\sum_\ell(1+\chi(\ell))\log\ell\,e^{-\ell/X},\\[3pt]
 F_q(u)&=\frac{d}{rX^2}\sum_{n\in\mathcal N_p\cap\mathcal F} n e^{-n/X}.
 \end{aligned}
```

其中 $`\ell`$ 跑素数。去掉失败条件后，$`F_q`$ 中的和连同归一化因子趋于 1，因为在每个类上都是步长 $`d/X\to0`$ 的黎曼和。又由素数定理 $`\sum_a w_a\le(1+o(1))X`$，由 [Brun–Titchmarsh 不等式，引理 2.2](https://arxiv.org/pdf/1410.8109#page=3) 和 020 式 (5) 的分部求和，

```math
 M=\max_a w_a\le\left(\frac{2}{1-1/u}+o(1)\right)\frac X{\varphi(d)}.
```

从 (2) 得到

```math
 \frac{\varphi(d)}{X^2}\sum_{a\to b}w_aw_b
 \ge 0.905\,k(1-F_q(u))-o(1).
 \qquad (4)
```

一端为 $`d`$ 的素因子时，其对数权总和至多 $`\log d`$，另一端的素数权总和为 $`O(X)`$，乘 $`\varphi(d)/X^2`$ 后为 $`o(1)`$。因此 (4) 包含从全体素数到单位类的误差。

同号边之和至多为 $`jM\sum_a w_a`$。对异号边，由交换两端可在每项中乘上 $`1+\chi(a)`$ 而不改变总和，再用上界 $`(k-j)M X B_q(u)`$。合并得

```math
 0.905\,k(1-1/u)(1-F_q(u))
 \le k-1+(k+1)B_q(u)+o(1).
 \qquad (5)
```

这里 $`B_q(u)`$ 非负且有界，各项误差只要求对每个固定 $`u>1`$ 趋于零。$`k-1`$ 正是同号边的代价。

## 5. 一个实零点允许的质量

沿任意 $`q\to\infty`$ 且存在 (1) 所排除实零点的序列，固定 $`c>0`$。同 [020 式 (7)](020-odd-bias.md)，有

```math
 \int_{\mathbb R}c e^{-cu}B_q(u)\,du
 \le\frac c2+\frac{\varepsilon_p}{c+\varepsilon_p}+o(1).
 \qquad (6)
```

对偶实特征，令 $`\sigma=1+c/\log q`$，[完备函数的 Hadamard 乘积](https://people.math.harvard.edu/~elkies/M229.22/pnt_q.pdf#page=1) 中的伽马因子改为 $`\Gamma(\sigma/2)`$，其对数导数仍有界。以 $`1/2`$ 为中心把相反的零点配对，函数方程消去一次指数项，中心若有零点则单独保留。对数导数取实部，每个零点给出非负的 $`\Re(1/(\sigma-\rho))`$。只取 $`\beta`$ 得 $`-L'/L(\sigma,\chi)\le\tfrac12\log q-1/(\sigma-\beta)+O(1)`$。再用 $`X=q^u`$ 换元，将素数幂的非负项补入，就得到 (6)。

当 $`k=1`$ 时，(5) 强于 020 式 (6)，按该文第 4、5 节取 $`c=1/6`$、$`\varepsilon_p=1/30`$ 即得矛盾，除非有失败项。具体而言，因 $`F_q(u)\le1+o(1)`$，可将 $`0.905`$ 降为 $`0.89`$。该文的积分论证只用 $`F_q`$ 非负以及 (5) 的逐点误差，故仍得

```math
 \liminf_{q\to\infty}\int_1^\infty c e^{-cu}(1-1/u) F_q(u)\,du>1/60.
```

这里可以直接用 Fatou 引理于 $`B_q(u)+(89/200)(1-1/u)F_q(u)`$。若冻结命题成立，随着 $`d/p`$ 趋于无穷，$`F_q`$ 最终恒为零，矛盾。

对其余三种情况，按表取 $`t,b`$，令 $`c=1/(3t)`$。

| $`p`$ | $`k`$ | $`t`$ | $`b`$ |
| --- | --- | --- | --- |
| 5 | 3 | 8 | $`9/100`$ |
| 7 | 5 | 16 | $`1/25`$ |
| 11 | 9 | 128 | $`1/125`$ |

逐行有

```math
 (k+1)b\le0.905\,k(1-1/t)-(k-1),\qquad
 \frac{c}2+\frac{\varepsilon_p}{c+\varepsilon_p}+\frac1{2500}
 <\frac7{10}b .
```

故在 $`t\le u\le15t`$ 上，(5) 给出 $`B_q(u)+F_q(u)\ge b-o(1)`$。该段的权积分为 $`e^{-1/3}-e^{-5}>7/10`$，用前者的三次泰勒下界及 $`e^5>100`$ 即可。用 Fatou 引理和 (6)，得到

```math
 \liminf_{q\to\infty}\int_t^{15t} c e^{-cu}F_q(u)\,du>\frac1{2500}.
 \qquad (7)
```

同样，这与冻结命题矛盾，证明了 (1)。更具体地，若有这样的零点序列，则对其中每个充分大的导子，至少有一个 $`q^t\le X\le q^{15t}`$ 使 $`\mathcal N_p`$ 内失败和数的归一化指数权质量超过 $`1/2500`$。

## 6. 边界和核验范围

当 $`p=13`$ 时，$`k=11`$。即使让 $`u`$ 趋于无穷，(5) 中的 $`0.905 k`$ 也小于 $`k-1`$。换成 008 的最优一致比例 $`0.90603033\ldots`$ 仍不够。这只排除了直接沿用这两个常数的论证。若能针对导子实际的素因子估计主弧保留比例，仍可能改进。

[EvenBias.lean](../lean/EvenBias.lean) 使用 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/EvenBias.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.EvenBias.rows | 已知非负矩阵的行和，控制各行贡献 |
| BOC.EvenBias.opposite | 对称的异号边可乘以一端的非负标签后再估计 |
| BOC.EvenBias.extract | 由配对下界和上界提取质量下界的代数步骤 |
| BOC.EvenBias.constants | 后三组常数的两个有理不等式 |

余类结构、解析估计、极限及必要条件仍为纸面证明。下一步检验能否在保留导子和小素数同余条件的前提下，用整个等差数列上的平均直接检验 039 式 (3) 的右侧。冻结命题未证。
