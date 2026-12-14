# 020 · 从冻结不等式到奇实特征的实零点

2026-12-14 · [题面](../README.md) · [前一篇](019-shapes.md) · [Lean](../lean/OddBias.lean)

[019](019-shapes.md) 的形状模型允许两端总取相反符号。在整数上也有一种精确的相反关系。若 $`\chi`$ 为模 $`q`$ 的奇实特征，$`q\mid n`$，则 $`\chi(n-p)=-\chi(p)`$。当两端都是与 $`q`$ 互素的素数时，其中一端必须取正号。因此，需要检查冻结不等式实际要求多少正号素数。

## 1. 结论与方向

记 $`J(n)`$ 为[原命题](../README.md)规定的实部，所有弧、移位、截断都保持原样。定义失败集合

```math
\mathcal F=\{n\ge 4: 2\mid n,\ J(n)<-n/1152\}.
```

下面证明一个**必要条件**。如果 $`\mathcal F`$ 有限，那么对每个充分大的导子 $`q`$ 和每个奇实本原特征 $`\chi\bmod q`$，

```math
\boxed{L(\beta,\chi)\ne 0\qquad
  \left(1-\frac{1}{30\log q}\le\beta<1,\quad\beta\in\mathbb R\right).}
\qquad (1)
```

还能定位假如存在这些实零点，冻结不等式会在哪里失败。沿任何 $`q\to\infty`$ 且出现 (1) 所排除零点的序列，令

```math
d=\mathrm{lcm}\left(q,\prod_{p\le\sqrt{\log q}}p\right).
```

则对序列中每个充分大的 $`q`$，存在 $`q^{1.001}\le X\le q^{60}`$ 和 $`I\subset[X/100,10X]`$，$`|I|\ge X/100`$，使得

```math
\boxed{\#\{n\in I:d\mid n,\ n\in\mathcal F\}
\ \ge\ \frac1{100}\#\{n\in I:d\mid n\}.}
\qquad (2)
```

比例只在这些倍数中计算。没有假设或证明这样的零点实际存在。本文也没有证明反向蕴含或给出有效的起始导子。

由哥德巴赫表示数限制实零点的思路见 [Goldston–Suriajaya](https://arxiv.org/abs/2104.09407)、[Friedlander–Iwaniec](https://arxiv.org/abs/2105.09038) 和 [Bhowmik–Grimmelt](https://arxiv.org/abs/2607.27282)。这里从带移位的单侧次弧界出发，先给模数补上小素数，再对素数所在的两个相反余类用上筛。只需奇特征一侧的偏差估计。

## 2. 补上小素数的用途

$`d`$ 为偶数且 $`d=q^{1+o(1)}`$。对 $`d\mid n`$，完整奇异级数满足

```math
\mathfrak S(n)\ge \mathfrak S(d)=
\frac{d}{\varphi(d)}
\prod_{p\nmid d}\left(1-\frac1{(p-1)^2}\right)
=(1-o(1))\frac{d}{\varphi(d)} .
```

最后一个乘积趋于 1，因为遗漏的素数都趋于无穷。还有 $`d/\varphi(d)\to\infty`$。这同时使得移位主弧的有界损失可略。

具体而言，令 $`R(n)=\sum_{p+p'=n}\log p\log p'`$，包括所有有序素数对。由 [001 的全圆恒等式](001-multiples-of-six.md)，移位的全圆计数非负，去掉素数端点限制也只会增加中心计数。所以

```math
R(n)\ge J(n)+M(n)-AM-o(n).
```

[004](004-truncation.md) 给出 $`AM=O(n)`$，[008](008-divisors.md) 给出 $`M(n)\ge(\alpha-o(1))n\mathfrak S(n)`$，其中 $`\alpha=e^{-\gamma}(3-2\log 2)>0.89`$。例如 $`\gamma\le\sum_{j\le64}1/j-6\log 2<0.59`$，用 $`0.6931<\log 2<0.694`$ 和 $`e^{0.59}<1.81`$ 即足够。因此一致地

```math
d\mid n,\quad n\notin\mathcal F\quad\Longrightarrow\quad
R(n)\ge 0.89\, n\,d/\varphi(d)
\qquad (3)
```

对充分大的 $`q`$ 成立。补上小素数后这条结论不要求 $`q`$ 本身有很多小素因子。

## 3. 由反射配对控制素数偏差

固定 $`u>1`$，取 $`X=q^u`$，定义

```math
F_q(u)=\frac d{X^2}\sum_{\substack{d\mid n\\n\in\mathcal F}}n e^{-n/X},
\qquad
B_q(u)=\frac1X\sum_{p}(1+\chi(p))\log p\,e^{-p/X}.
```

将第一式中的失败条件去掉，得到 $`(d/X)^2 e^{-d/X}/(1-e^{-d/X})^2\le1`$，逐点趋于 1。对模 $`d`$ 的单位类 $`a`$，令 $`r_a=\sum_{p\equiv a\bmod d}\log p\,e^{-p/X}`$。由 (3)，

```math
\frac{\varphi(d)}{X^2}\sum_a r_a r_{-a}
\ge 0.89(1-F_q(u))-o(1).
\qquad (4)
```

实际相加的素数若有一端整除 $`d`$，另一端也只能是同一个素数，所有这类项合计至多 $`O(\log^2 d)`$。余项便是所有 $`d\mid n`$ 的 $`R(n)e^{-n/X}`$ 之和去掉这些例外。

用 [Brun–Titchmarsh 不等式，引理 2.2](https://arxiv.org/pdf/1410.8109#page=3) 得

```math
\max_a r_a\le\left(\frac{2}{1-1/u}+o(1)\right)\frac X{\varphi(d)} .
\qquad (5)
```

确实，令 $`\theta_a(t)=\sum_{p\le t,\ p\equiv a\bmod d}\log p`$，则 $`r_a=\int_0^\infty\theta_a(Xv)e^{-v}dv`$。在 $`t\ge X/(\log X)^3`$ 上用 $`\theta_a(t)\le 2t\log t/(\varphi(d)\log(t/d))`$，对数比随 $`t`$ 递减。其余用 $`(t/d+1)\log X`$，积分为 $`o(X/\varphi(d))`$。

因 $`\chi(-a)=-\chi(a)`$，在和中反射换元给出

```math
\sum_a r_a r_{-a}=\sum_a(1+\chi(a))r_a r_{-a}
\le (\max_a r_a)\,X B_q(u).
```

这里将特征从模 $`q`$ 拉回模 $`d`$ 的单位类，补回所有素数时系数非负。由 (4)、(5) 得

```math
B_q(u)\ge\frac{89}{200}(1-1/u)(1-F_q(u))-o(1).
\qquad (6)
```

同一推导也适用于换成负号的 $`1-\chi(p)`$。上述误差只需对每个固定 $`u>1`$ 趋于零。

## 4. 只留一个实零点

设 $`c=1/6`$，$`\sigma=1+c/\log q`$。在 (6) 的左边补上 $`u\le1`$ 的非负积分。先换元 $`X=q^u`$，再换成 $`p/X`$，得到

```math
\begin{aligned}
\int_{\mathbb R}c e^{-cu}B_q(u)\,du
&=(\sigma-1)\Gamma(\sigma)\sum_p
  (1+\chi(p))\frac{\log p}{p^\sigma}\\[3pt]
&\le(\sigma-1)\Gamma(\sigma)
 \left(-\frac{\zeta'}{\zeta}(\sigma)-\frac{L'}L(\sigma,\chi)\right).
\end{aligned}
```

补入的素数幂系数均非负。若存在 (1) 所述实零点 $`\beta`$，则

```math
-\frac{L'}L(\sigma,\chi)
\le \tfrac12\log q-\frac1{\sigma-\beta}+O(1).
```

这是[完备函数的 Hadamard 乘积](https://people.math.harvard.edu/~elkies/M229.22/pnt_q.pdf#page=1)的直接结果。以 $`1/2`$ 为原点将零点按正负配对，函数方程使一次指数项消失。对数导数的实部为各零点 $`\rho`$ 的 $`\Re(1/(\sigma-\rho))`$ 之和，均非负。保留 $`\beta`$，移去完备因子 $`(q/\pi)^{(s+1)/2}\Gamma((s+1)/2)`$ 即得。连同 $`-\zeta'/\zeta(\sigma)=1/(\sigma-1)+O(1)`$，得到

```math
\int_{\mathbb R}c e^{-cu}B_q(u)\,du
\le \frac c2+\frac{1/30}{c+1/30}+o(1)=\frac14+o(1).
\qquad (7)
```

## 5. 从平滑权返回有限区间

写

```math
U=\int_1^\infty c e^{-cu}(1-1/u)\,du,\qquad
Z_q=\int_1^\infty c e^{-cu}(1-1/u)F_q(u)\,du .
```

(6) 右侧主项减左侧的正部至多为 1，且逐点趋于零。用支配收敛和 (7)，沿假定的零点序列有

```math
\frac{89}{200}(U-Z_q)\le\frac14+o(1).
```

这里有严格余量。用 $`e^{-1/6}>0.845`$（三次 Taylor 下界），并在 $`[1/6,1]`$ 用 $`e^{-t}\le1-t+t^2/2`$，得

```math
\begin{aligned}
U&=e^{-1/6}-\frac16\int_{1/6}^\infty e^{-t}\frac{dt}{t}\\[3pt]
&>\frac{845}{1000}-\frac16\left(
  \frac95-\frac56+\frac{35}{144}+\frac38\right).
\end{aligned}
```

括号中用到了 $`\log 6<9/5`$ 和 $`e^{-1}<3/8`$。代入得到 $`\liminf Z_q>1/60`$。所以 $`\mathcal F`$ 不可能有限，证明了 (1) 的逆否形式。

为得 (2)，去掉 $`1<u<1.001`$ 和 $`u>60`$ 的贡献，损失不超过 $`0.001/6+e^{-10}`$。故对充分大的 $`q`$ 可以在剩余范围取到 $`F_q(u)>1/65`$。令 $`X=q^u`$、$`h=d/X=o(1)`$，则 $`F_q(u)`$ 是以 $`h`$ 为步长、只在失败倍数处保留的 $`t e^{-t}`$ 的黎曼和，$`t=n/X`$。删去 $`t\notin[0.01,10]`$ 的损失不超过

```math
\frac{0.01^2}{2}+11e^{-10}+o(1)<0.0006
```

（尾段单调）。在剩余区间按函数值水平积分。每个上水平集都是区间，水平参数的总长度至多 $`1/e<3/8`$。把长度小于 $`0.01`$ 的区间全部丢掉，损失至多 $`(0.01+h)3/8`$。若所有较长区间的失败比例都小于 $`1/100`$，这些区间的贡献之和至多为完整黎曼和的百分之一，即至多 $`0.01+o(1)`$。合计小于 $`1/65`$，矛盾。将所得区间放大 $`X`$ 倍得 (2)。

## 6. 核验范围

[OddBias.lean](../lean/OddBias.lean) 在 Lean 4.36.0、同 009 的 Mathlib 下严格通过，仅标准三公理。可运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/OddBias.lean
```

| 定理 | 已核验范围 |
| --- | --- |
| BOC.OddBias.localBound | 相反标签和两个非负余类权的单对不等式 |
| BOC.OddBias.reflection | 有限余类按置换加总后的偏差界 |
| BOC.OddBias.primitive | 指数二次上界除以变量的原函数 |
| BOC.OddBias.gap | 简化的零点排除常数余量 |
| BOC.OddBias.loss | 采用较强指数下界后仍能容纳的失败质量 |

主弧、筛法、解析数论输入、极限过程及区间提取均为纸面论证。这个方向揭示了固定和数的同余限制。即使排除上述实零点，也仍须控制素数在相反余类内部的加法配对。
