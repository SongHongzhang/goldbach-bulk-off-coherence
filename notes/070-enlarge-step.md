# 070 · 从指定导子出发构造几乎处处同值的余类

2026-12-14 · [题面](../README.md) · [前一篇](069-progression-projection.md) · [Lean](../lean/EnlargeStep.lean)

[069](069-progression-projection.md) 对每个小于辅助弧上限的偶模数都给出短区间平均。有些未整除步长的导子与步长有很大的公因数，它们仍可能影响许多单项。这里把步长逐步扩大，再对没有加入的导子证明间距下界。整个构造可从指定的一个导子或一组导子的公倍数出发。

## 1. 结论

沿用 069 的 $`H,h,k`$、零点表 $`\mathcal I_0`$ 和函数 $`U_D(x;t)`$。在 [066](066-conductor-gap.md) 的参数中取 $`\epsilon=1/2`$，在导子对数之间选择更长的空区间，再确定 $`Q`$，见第 2 节。

对任意正整数

```math
 e\le Q\exp(-2H/h)
```

都能选取一个与余类、区间无关的偶数 $`D`$，满足

```math
 e\mid D,\qquad D\le Q\exp(-H/h).
 \qquad (1)
```

对每个偶余类 $`t\bmod D`$ 及每个区间

```math
 [x,x+y]\subseteq[n,2n],\qquad
 n\exp(-H/(2h))\le y\le n/H^2 ,
```

在其中 $`m\equiv t\pmod D`$ 的整数中，除至多 $`O(\exp(-cH/h^2))`$ 的比例外，全都满足

```math
 \frac{J(m)}m=U_D(x;t)+O(k/h).
 \qquad (2)
```

这里 $`c>0`$ 固定。对每个区间、每个余类分别控制例外比例，各自的例外项可以不同。特别地，若右边主项小于 $`-1/1152-Ck/h`$ 且 $`C`$ 足够大，则这一余类中除上述比例以外的每一项都会违反题面不等式。这个结论是纸面推导。

## 2. 让步长含有指定导子

在 066 第 3 节把每个候选区间长度从 $`2h^2`$ 改成 $`2H/h`$。有 $`O(\sqrt h)`$ 个零点，全部候选区间总长 $`O(H/\sqrt h)=o(\delta H)`$，选取仍可行。所得

```math
 n^\delta\le Q\le n^{2\delta},\qquad
 d_i\le Q\exp(-2H/h)\quad(i\in\mathcal I_0).
```

由于 $`H/h>h^2`$ 最终成立，066 至 069 所用的估计均保留。现在每个导子都可以单独取作 $`e`$。

令

```math
 z=H/(20h),\qquad M=\lfloor\exp(H/h^2)\rfloor,\qquad
 D_0=e\prod_{p\le z}p.
```

从 $`D_0`$ 开始，只要有表内的导子 $`d`$ 使得

```math
 1< d/(d,D)\le M,
```

就将当前 $`D`$ 乘以 $`d/(d,D)`$。每一步至少增加一个整除步长的导子，原来整除的都仍整除。最多经过 $`O(\sqrt h)`$ 步，得到

```math
 \begin{aligned}
 &d_i\mid D\quad\text{或}\quad d_i/(d_i,D)>M,\\[3pt]
 &\log(D/e)\le (1+o(1))z+O(\sqrt h\,H/h^2)< H/h.
 \end{aligned}
 \qquad (3)
```

第二行用了素数定理。由此得 (1)。需要重新检查已经看过的导子，因为增大 $`D`$ 可能使原来很大的商变小。

## 3. 未整除步长的导子只能影响稀少的项

设 $`N`$ 为所选区间及余类内的项数，将各项写成 $`m_j=m_0+Dj`$。有 $`N\asymp y/D\ge n^{3/4}`$，这里及以下均取 $`n`$ 充分大。取 $`B=h^{24}`$。

固定一个 $`d\nmid D`$ 的表内导子。若 $`i< j`$ 都有 $`d/(d,m_\ell)\le B`$，记这两个商为 $`u,v`$，则 $`d\mid u m_i`$ 且 $`d\mid v m_j`$。由相减，

```math
 d\mid uvD(j-i),\qquad
 M<\frac d{(d,D)}\le uv(j-i)\le B^2(j-i).
```

所以单个导子至多影响 $`1+NB^2/M`$ 项。将比例对全部导子相加，有

```math
 \ll\sqrt h\,(1/N+B^2/M)\ll\exp(-H/(2h^2)).
```

在其余每个 $`m`$ 上，只要有一端导子未整除 $`D`$，由 [068 第 4 节](068-conductor-blocks.md) 其完整算术系数便为 $`O(h^{-7})`$。按 066 的零点总权求和，合计仍为 $`O(h^{-7})`$。

两端导子均整除 $`D`$ 时，按 065 的单位类平均，完整系数正好是 $`\mathfrak S(m) B_D(i,j;t)`$。仍按 069 将复幂的自变量从 $`m`$ 换到 $`x`$。于是对未被排除的每一项，

```math
 \frac{J(m)}m-E_n^{(Q)}(m)
 =\mathfrak S(m)F_D(x;t)-\frac{M_m(m)}m+O(k/h).
 \qquad (4)
```

这里 $`|F_D(x;t)|\ll1`$，由 $`|B_D(i,j;t)|\le1`$、Beta 函数的一致界以及 066 的总权界得到。只要 $`m`$ 满足上面关于所有未整除导子的商的条件，(4) 就成立，无需对该项另作平均假设。

## 4. 控制额外素因子和弧外项

按 [060 第 3、4 节](060-progression-tail.md) 的思路，取

```math
 \mathcal P=\{p:z< p\le H^3,\ p\nmid D\},\qquad
 a=\lceil H/h^3\rceil .
```

$`\mathcal P`$ 中任意 $`a`$ 个不同素数的乘积 $`g`$ 至多为 $`H^{3a}=n^{o(1)}`$，与 $`D`$ 互素。数列中被 $`g`$ 整除的项所占比例至多为 $`1/g+1/N\le2/g`$。故至少含 $`a`$ 个这样素因子的项的比例至多为

```math
 2H^{-a/2}\prod_{p\in\mathcal P}(1+\sqrt H/p)
 \le 2\exp\big(-ah/2+O(\sqrt H h)\big)
 \ll \exp(-H/(3h^2)).
```

对其余的项，$`D`$ 之外整除 $`m`$ 的素因子的倒数和至多为 $`a/z+O(H^{-2})\ll h^{-2}`$。对未整除 $`m`$ 的外部素数，局部绝对系数和 $`\ll1/z`$。乘上全部绝对系数和 $`O(h)`$，并计入固定题面截点的小误差，即得

```math
 \mathfrak S(m)=\mathfrak S_D(t)+O(1/h),\qquad
 \frac{M_m(m)}m=C_D(q_0;t)+O(1/h).
```

最后，068 式 (3) 给出全区间内 $`|E_n^{(Q)}(m)|>1/H`$ 的偶数至多 $`O(nH^8/Q)`$ 个。即便都落入同一条数列，比例也至多为

```math
 O\left(\frac{nH^8D}{Qy}\right)
 \ll H^8\exp(-H/(2h)).
```

合并三类例外和 (4)，即得 (2)。

## 5. 核验范围

[EnlargeStep.lean](../lean/EnlargeStep.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/EnlargeStep.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.EnlargeStep.extend | 将原步长乘以缺少的商后得到导子的倍数 |
| BOC.EnlargeStep.enlarge | 有限表上构造最终步长，并给出增长上界与商的二分条件 |
| BOC.EnlargeStep.quotient | 从整除关系中消去步长与导子的公因子 |
| BOC.EnlargeStep.gap | 未整除导子两次出现小商时的间距下界 |

零点选择、素因子计数、解析估计与 (2) 为纸面推导。指定的原中心仍可能落在例外项内。下一步利用 (4) 分别检验原中心的显式修正和弧外系数，避免将同一余类的典型值直接代入原中心。冻结命题未证。
