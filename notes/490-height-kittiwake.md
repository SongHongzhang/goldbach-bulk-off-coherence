# 490 · 在稀疏同余类上同时估计两轴方程

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightKittiwake.lean)

为比较 [489](489-height-whimbrel.md) 的图差，需让均方估计能看见 [488](488-height-sandpiper.md) 的大偏差。设 $`H=\log X,\ h=1+\log H,\ Z=H^{1/4}`$。给定常数 $`A\ge 1`$，可以从不超过 $`Z`$ 的素数积中删掉一些奇素因子，余下偶数 $`W`$ 满足

```math
 \log W\sim Z,\qquad W/\varphi(W)\asymp h.
```

对每个余类 $`c\bmod W`$，在 $`1\le t\le4X,\ t\equiv c\bmod W`$ 上用均匀概率记均方根为 $`\|\cdot\|_{2,c}`$。对任意互素正整数 $`a,b`$，$`ab\le H^4`$，一致有

```math
 \boxed{\left\|\sum_{aP+bL=t}\log P\log L
 -\frac{t}{ab}\mathfrak S_{a,b}(t)\right\|_{2,c}\ll_A X H^{-A}.} \qquad (1)
```

$`P,L`$ 是有序素数，不截下端。以 $`c_q`$ 记 Ramanujan 和，设

```math
 \mathfrak S_{a,b}(t)=
 \prod_{\ell\nmid ab}\left(1+\frac{c_\ell(t)}{(\ell-1)^2}\right)
 \prod_{\ell\mid ab}\left(1-\frac{c_\ell(t)}{\ell-1}\right)
```

两积只遍历素数。此处是辅助分割，不更动冻结主弧。

## 1. 只需防一种导子

取 $`D=\lfloor\exp(H^{1/3})\rfloor`$。用 [Strömbergsson 定理 15.1，式 (509)](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=222) 和 [Page 唯一性与 Siegel 界，推论 3 和定理 12](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf)。对 $`q\le D`$、单位类 $`u`$ 和 $`\sqrt X\le y\le4X`$，

```math
 \sum_{P\le y,\ P\equiv u\bmod q}\log P
 =\frac{y}{\varphi(q)}
 -[d\mid q]\frac{\chi(u)y^\beta}{\varphi(q)\beta}
 +O(y\exp(-c_0\sqrt H)).
```

这里只列出落在 $`\beta>1-c_1/\log D`$ 的可能唯一的本原实特征 $`\chi`$ 及其导子 $`d\le D`$。$`c_1`$ 取小于两个定理的常数，其他零点项及素数幂均在误差内。若没有则全删第二项。若有，Siegel 界给 $`d>H^B`$ 对任意固定 $`B`$ 最终成立。

取 $`K=2A+30`$。必要时从初积逐一删去整除 $`d`$ 且大于 $`h`$ 的素数，直到 $`d/(d,W)>H^K`$。可行，因为小于等于 $`h`$ 的素数积为 $`H^{O(1)}`$。最后一次前已删乘积不超过 $`H^K`$，总共删 $`O_K(h/\log h)`$ 个，对数总和 $`O_K(h)`$，倒数和 $`o(1)`$。由素数定理及 Mertens 乘积即得两项大小。无例外时不用删。

## 2. 辅助弧上的系数

令 $`e(x)=\exp(2\pi i x)`$，$`S_a(\alpha)=\sum_{aP\le4X}(\log P)e(aP\alpha)`$。在圆上每个既约 $`u/q`$、$`q\le D`$ 取半宽 $`D/X`$，各弧不交。外部对 $`a\alpha`$ 用分母至 $`\lfloor X/\sqrt D\rfloor`$ 的 Dirichlet 逼近。分母必大于 $`\sqrt D`$，否则除以 $`a`$ 并约分即回弧内。故 [178 第 4 节](178-pair-mask.md) 的 Vinogradov–Vaughan 界给 $`|S_a|\ll X D^{-1/5}`$。用 $`\int|S_b|^2\ll XH`$ 和 Parseval，外部乘积的系数在所限余类上的均方根至多 $`O(X\sqrt{WH} D^{-1/5})`$。

内弧写 $`\alpha=u/q+\theta,\ q_a=q/(q,a),\ u_a=au/(q,a)`$。分部求和得到

```math
 S_a(\alpha)=\frac{\mu(q_a)}{\varphi(q_a)} I_a(1)
 -[d\mid q_a]\frac{G_a}{\varphi(q_a)} I_a(\beta)
 +O(X\exp(-c_2\sqrt H)),
 \qquad
 I_a(v)=\int_0^{4X/a}y^{v-1}e(a\theta y)\,dy.
```

这里 $`G_a=\sum_{x\bmod q_a}^{*}\chi(x)e(u_a x/q_a)`$ 只在 $`d\mid q_a`$ 时使用。去掉非单位类素数及小于平方根的初段，分部求和及单位类求和只多付 $`D^{O(1)}`$，可减小 $`c_2`$ 吸收。两和相乘后的误差在总弧长 $`O(D^3/X)`$ 上积分也足够。

有 $`|G_a|\le\sqrt d`$。事实上用 Möbius 展开互素限制，除数 $`r\mid q_a`$ 中与 $`d`$ 不互素的项消失，其余按模 $`d`$ 分组，因 $`u_a`$ 为单位，只有 $`q_a/r=d`$ 可能留下。此时用本原 Gauss 和的模。对 $`b`$ 同理。

## 3. 限制余类后的频率碰撞

任一含例外项的乘积只用 $`d\mid q`$。对固定的两种积分指标 $`v,w`$，公共的积分因子

```math
 \int_{-D/X}^{D/X} I_a(v) I_b(w)e(-t\theta)\,d\theta
```

由 Plancherel 和 Cauchy 不等式为 $`O(X/(ab))`$，因 $`v,w\ge3/4`$。对每个 $`q`$，剩余的系数为 $`\sum_u^* A_u e(-tu/q)`$，其中 $`|A_u|\ll ab\,h^2d/q^2`$，用到 $`q/\varphi(q)\ll h`$ 对 $`q\le D`$ 一致成立。

写 $`g=(q,W)`$。沿余类走动，周期为 $`q/g`$，每个频率至多 $`g`$ 项碰撞。在整周期用正交性，每组用 Cauchy，再把余段补成一整周期，均方根至多 $`\sqrt{2qg}\max|A_u|`$，因为样本数远超过 $`D`$。写 $`q=dr`$，用 $`(dr,W)\le(d,W)(r,W)`$，各模均方根之和至多

```math
 \ll ab\,h^2\sqrt{\frac{(d,W)}d}
 \sum_{r\ge1}\frac{\sqrt{(r,W)}}{r^{3/2}}
 \ll ab\,h^3 H^{-K/2}.
```

末步将根号放大为 $`\sum_{e\mid W,e\mid r}\sqrt e`$，再用 $`\sum_{e\mid W}1/e\ll h`$。乘回积分因子即够。这个论证同时处理一端和两端的例外项。

## 4. 普通项的尾

普通项求完 $`u`$ 后为 $`c_q(t)\mu(q_a)\mu(q_b)/(\varphi(q_a)\varphi(q_b))`$。因 $`(a,b)=1`$，只有平方自由数留下，展开正是所列乘积。把普通积分延至全轴得到 $`t/(ab)`$，由 $`|I_a(1)|\ll1/(a|\theta|)`$ 知代价 $`O(X/(abD))`$。

**第 514 轮补正。** 若 $`(ab,t)>1`$，有某个素数整除一端系数与右侧，它强制另一端的素数等于该素数。因此实际和至多 $`O(H^2)`$，奇异级数为零，这些右侧先直接处理。以下只在 $`(ab,t)=1`$ 的右侧识别普通项，前面的误差估计可在整个余类取范数。共同因子处不适用下面的逐项绝对界。另见 [514 第 3 节](514-height-cotinga.md)。

为同时核查两处截尾，将系数绝对值乘 $`q^{1/h}`$ 后求和。素数 $`\ell\mid abt`$ 的局部因子至多 $`1+O(\ell^{-1+1/h})`$，其余至多 $`1+O(\ell^{-2+1/h})`$。前者在 $`\ell\le H`$ 用 Mertens 倒数和，大于 $`H`$ 的至多 $`O(H)`$ 个，合计乘积 $`h^{O(1)}`$。所以分母大于 $`D`$ 的尾为 $`O(h^{O(1)}D^{-1/h})`$。合并得到 (1)。

下一步把这项估计用于共同赋值，须检查约去同命中轴后的抽样重数，以及步长随中心变化造成的偏差。这里没有得出任意指定中心的逐点估计。

Lean 核验碰撞分组的界、最大公因数、尺度、余段和局部因子。解析估计、正交性应用和渐近为纸面证明。
