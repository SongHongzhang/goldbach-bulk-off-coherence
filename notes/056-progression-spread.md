# 056 · 同一余类中几乎所有和数的冻结积分接近同一个值

2026-12-14 · [题面](../README.md) · [前一篇](055-residue-main.md) · [Lean](../lean/ProgressionSpread.lean)

[041](041-progression-mean.md) 证明，如果显式修正在某处低于题面下界一个固定量，同一条等差数列中至少有一部分和数也会违反题面。现在可以把“一部分”提高到**除了比例至多为对数负 79 次幂的项以外，全部违反**。这里仍然没有假设 [039](039-arc-residue.md) 的剩余积分估计。

## 1. 每个余类的一个数

取充分大的偶数 $`n`$，$`H=\log n`$、$`h=\log H`$。用 [055](055-residue-main.md) 的小导子特征、$`d,\beta,\lambda,\theta_d`$ 和足够小的固定常数 $`c_0`$。没有该特征时取 $`d=1`$，相应修正为零。扩大纳入模数的素数范围，令

```math
 z=\frac{c_0H}{4h},\qquad
 D=\mathrm{lcm}\left(d,\prod_{p\le z}p\right),\qquad
 Q=\lfloor\log_2(n+2)\rfloor^2 .
```

由素数定理，仍有 $`\log(Dq)\le 2c_0H/h`$ 对 $`q\le H^{200}`$ 成立，若 $`d=1`$ 还有 $`Dq\le\exp(c_0H/h)`$。055 对 $`D`$ 的下限要求也满足，故该文结论继续成立。

对偶余类 $`t\bmod D`$，写 $`c_q(t)`$ 为 Ramanujan 和，定义

```math
 \begin{aligned}
 T(y)&=\int_{-y}^y\left(\frac{\sin\pi v}{\pi v}\right)^2dv,\\[3pt]
 C_D(t)&=\sum_{\substack{q\mid D\\ q\le Q}}
 \frac{\mu(q)^2 c_q(t)}{\varphi(q)^2}T(Q/q),\\[3pt]
 U_D(t)&=\mathfrak S_D(t)\big(1+e^{-2\lambda}\theta_d(t)\big)-C_D(t),\\[3pt]
 A_D(t)&=U_D(t)-\frac1{2L_n}\sum_{i=1}^{L_n}
 \big(U_D(t+2^i)+U_D(t-2^i)\big).
 \end{aligned}
 \qquad (1)
```

$`\mathfrak S_D`$ 是 041 式 (4) 的局部乘积，$`L_n`$ 是题面长度。这里每项都只用模 $`D`$ 的信息和固定的中心参数。

**纸面结论。** 对每个偶余类 $`t`$，在 $`n\le m\le2n`$、$`m\equiv t\bmod D`$ 的和数中，除至多 $`O(n/(DH^{79}))`$ 个以外，均有

```math
 \frac{J(m)}m=A_D(t)+O(h^3/H).
 \qquad (2)
```

$`J(m)`$ 始终用 $`m`$ 自己的素数范围、弧、截断和移位长度。$`A_D(t)`$ 不随同一余类内的 $`m`$ 改变。

## 2. 从互补除数得到模数外的控制

先固定任意一条模 $`D`$ 的数列，在 $`[n/2,3n]`$ 上记平均为 $`\mathbb E`$。设 $`\nu(v)`$ 是整除 $`v`$ 却不整除 $`D`$ 的不同素数的个数。对每个 $`v`$ 有

```math
 2^{\nu(v)}\le2\sum_{\substack{g\mid v,\ g\le\sqrt{3n}\\(g,D)=1}}1 .
```

确实，把这些素数的每个子集与其补集配对。两者乘积之积至多为 $`v`$，故至少一个不超过 $`\sqrt{3n}`$。不同子集产生不同平方自由除数。空集情形同样成立。

由于 $`(g,D)=1`$ 时整除频率为 $`O(1/g+D/n)`$，有

```math
 \mathbb E\,2^{\nu(v)}\ll
 \sum_{g\le\sqrt{3n}}(1/g+D/n)\ll H.
```

所以 $`\nu(v)>160h`$ 的比例为 $`O(H^{1-160\log2})=O(H^{-109})`$。对其余各项，

```math
 \sum_{\substack{p\mid v\\p\nmid D}}\frac1p
 \le\frac{160h}{z}\ll h^2/H .
 \qquad (3)
```

对中心及 $`v=m\pm2^i`$、$`1\le i\le L_{2n}`$ 分别使用并取并集，异常比例仍为 $`O(H^{-108})`$。

## 3. 奇异级数和主弧同时稳定

当 (3) 成立时，外部的绝对局部系数满足

```math
 \sum_{p\nmid D}\frac{|c_p(v)|}{(p-1)^2}
 \ll\sum_{\substack{p\mid v\\p\nmid D}}\frac1p+
 \sum_{p>z}\frac1{p^2}\ll h^2/H.
```

全体分母的绝对系数和为 $`O(h)`$。由欧拉乘积，平方自由分母中含有任意一个外部素数的总绝对贡献为 $`O(h^3/H)`$。因此同一个估计既给出

```math
 \mathfrak S(v)=\mathfrak S_D(v)+O(h^3/H),
```

也控制主弧中 $`q\nmid D`$ 的那部分，因为 $`0\le T\le1`$。

具体地，令 $`M_m(v)`$ 表示以和数 $`m`$ 的素数范围和主弧计算频率 $`v`$ 的实部。用 [001 第 2 节](001-multiples-of-six.md) 的展开，$`|v-m|\le\sqrt m`$ 时可取误差 $`O(H^{-8})`$，已经除以 $`m`$。将 $`Q_m=Q+O(H)`$ 换成 $`Q`$，由 041 第 5 节的端点估计代价 $`O(h/H)`$。于是

```math
 M_m(v)/m=C_D(v)+O(h^3/H).
 \qquad (4)
```

此处只需要 $`i\le L_m`$ 的移位。前面取并集时多算的移位无需满足自己的主弧展开。

另一方面，对 055 第 5 节已经同时控制的全部位置，$`v/m=1+O(n^{-1/2})`$，故

```math
 \frac{\mathcal R(v)}m=
 \mathfrak S_D(v)\big(1+e^{-2\lambda}\theta_d(v)\big)+O(h^3/H).
 \qquad (5)
```

这里把 $`\mathcal R(v)`$ 中两个素数的范围都换成题面中 $`m`$ 的范围，除以 $`m`$ 只需 $`O(H^2/\sqrt n)`$。因为过小素数和超过 $`m`$ 上端的素数只占 $`O(\sqrt n)`$ 个可能位置。

## 4. 代回原积分

用 [006 的正交分拆](006-circle.md) 和 [007 的截断界](007-clip.md)，将 (5) 减去 (4)，中心取一次，移位取带负号的平均。截断误差除以 $`m`$ 之后为 $`O(1/H)`$。每个 $`U_D`$ 都为 $`O(h)`$，所以把 $`L_m=L_n+O(1)`$ 改成 $`L_n`$ 只影响 $`O(h/H)`$。合并 055 的例外比例 $`O(H^{-79})`$ 和第 2 节的 $`O(H^{-108})`$，即得 (2)。

特别地，在同一条数列上有

```math
 \frac{\sum_{m\equiv t\bmod D,\ n\le m\le2n}J(m)}
      {\sum_{m\equiv t\bmod D,\ n\le m\le2n}m}
 =A_D(t)+O(h^3/H).
 \qquad (6)
```

异常项可用 $`|J(m)|/m\ll h`$，见 041 式 (9) 及其后的估计。即使用 Parseval 给出的 $`O(H)`$ 也足够。

## 5. 如果出现低于门槛的显式值

记 $`P_n=\mathfrak S(n)-M(n)/n+K_n`$、$`C=1/1152`$。有一个固定常数 $`B>0`$，只要

```math
 P_n\le-C-\frac B{\sqrt h},
 \qquad (7)
```

就有 $`m\equiv n\bmod D`$、$`n\le m\le2n`$ 的和数中，除至多 $`O(n/(DH^{79}))`$ 个外，全部满足 $`J(m)/m<-C`$。

证明用 [053 式 (3)](053-window-gap.md)。扩大 $`z`$ 后，该文的模数范围仍成立，且省略中心素因子的倒数和仍为 $`O((\log h)/h)`$，故可用同样的误差。代入 (6)，有

```math
 P_n\ge W_n A_D(n)-O(h^{-1/2}),\qquad
 W_n=1+O((\log h)/h).
```

取 $`B`$ 充分大，(7) 使 $`A_D(n)\le-C-1/\sqrt h`$。再由 (2) 及 $`h^3/H=o(1/\sqrt h)`$ 得到严格违反。这里没有断言满足 (7) 的和数实际存在。

## 6. 核验范围

[ProgressionSpread.lean](../lean/ProgressionSpread.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ProgressionSpread.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ProgressionSpread.divisorPairs | 全部子集与补集配对，至少一半的乘积不超过给定界 |
| BOC.ProgressionSpread.threshold | 从非负有限和估计超限项数 |
| BOC.ProgressionSpread.combine | 单点误差传过中心减加权移位平均的界 |

余类内的解析估计、(2) 和 (7) 的后果均为纸面证明。现有估计允许每条数列都留有异常项，也没有控制所有 $`A_D(t)`$ 的符号。冻结命题未证。
