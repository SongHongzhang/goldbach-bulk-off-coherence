# 162 · 中心和全部移位共用同一张零点表

2026-12-14 · [题面](../README.md) · [Lean](../lean/CommonPrime.lean)

[161](161-ratio-mask.md) 的导子依赖于和数 $`v`$。现在固定充分大的偶数 $`n`$，令 $`H=\log n,\ h=\log H`$。任选一个素数和一种奇偶性

```math
 64n^2< P<128n^2,\qquad \sigma\in\{1,-1\}.
```

以下覆盖全部偶数 $`|v-n|\le\sqrt n`$。恢复配对不需要 GRH，所有 $`v`$ 共用同一组模平方。只有实系数随 $`v`$ 变化。

## 1. 分数的分子分母之和

在 $`\mathbb F_P^\times`$ 中令

```math
 A_d=\{a/b:a,b\ge1,\ (a,b)=1,\ a+b=d\},\qquad d=v,\ 4v.
```

所有这些集合及其相反数两两不交，且各自逆闭。事实上，分子分母都小于 $`5n`$，两个交叉乘积之和小于 $`50n^2`$。模 $`P`$ 的等式只能来自有理数的等式，既约性又保证唯一性。故 $`|A_v|=\varphi(v)`$，$`|A_{4v}|=2\varphi(v)`$，最后一步使用了 $`v`$ 偶。定义

```math
 \begin{aligned}
 B_v(t)&=\mathbf1_{A_v}(t)-\tfrac12\mathbf1_{A_{4v}}(t),\\[2pt]
 W_v(t)&=B_v(t)+\sigma B_v(-t),\\[2pt]
 c_v(\chi)&=\frac1{P-1}\sum_t W_v(t)\overline{\chi(t)}.
 \end{aligned}
```

每个 $`W_v`$ 的和为零，逆闭性保证 $`c_v`$ 实值。它只在本原且 $`\chi(-1)=\sigma`$ 的特征上可能非零。下文的特征和均限于这个固定集合。由有限 Fourier 反演和 Parseval，

```math
 \sum_\chi c_v(\chi)=W_v(1)=0,\qquad
 \sum_\chi c_u(\chi)c_v(\chi)
 =\mathbf1_{u=v}\frac{3\varphi(v)}{P-1}.\qquad (1)
```

## 2. 不改变算术和的尺度

用 161 第 3 节的 $`w(x)=p(4x/9)`$ 和 [159](159-soft-cut.md) 的 $`\mathcal D,D(s),M(s)`$，统一在尺度 $`n`$ 上，取伸缩参数 $`n^{1/100}`$。令

```math
 S_\chi(f)=n^{-1/2}\sum_{l\ge1}\Lambda(l)\chi(l) f(l/n).
```

取 $`f=\mathcal D w`$。展开 $`\sum_\chi c_v(\chi)|S_\chi(f)|^2`$，每一对 $`l,m`$ 的系数为 $`W_v(l/m)`$，非单位取零。原窗支撑内 $`l,m\le153n/128`$，模 $`P`$ 仍只给出通常的正分数相等。因此 $`(l,m)=k(a,b)`$，$`k`$ 为正整数。因 $`l+m<3v`$，补入的 $`4v`$ 一层不可见，只可能有 $`a+b=v`$ 且 $`k=1,2`$。

若 $`k=2`$ 且两端冯·曼戈尔特权均非零，则两端都是 2 的幂，至多 $`O(H)`$ 对。若 $`k=1`$，所有不同素数的目标对都已计入。相等的素数对至多一对。去掉高次素数幂、两端截断以及 $`\mathcal D`$ 引入的短端变化后，得到

```math
 \sum_\chi c_v(\chi)|S_\chi(f)|^2
 =R_w(v)/n+O(n^{-1/100}H^2).
```

这里用到 $`w(x)=1`$ 在 $`x\le135/128`$ 成立，故覆盖 $`1+n^{-1/2}`$。$`R_w`$ 仍用题面上限 $`n`$。

## 3. 换窗时按直线计数

令 $`R\ge1`$。对任一 $`\pm a/b`$，在 $`1\le l,m\le Rn`$ 内只需考虑

```math
 bl\mp am=jP,\qquad |j|\le 5Rn^2/P .
```

只有 $`O(R)`$ 个整数 $`j`$。每条直线上两解之差为 $`(a,\pm b)`$ 的整数倍，且 $`\max(a,b)\ge v/2`$，所以每条至多 $`O(R)`$ 个点。支撑大小为 $`O(n)`$，合计 $`O(nR^2)`$。

用 159 的解析乘子换窗。按 $`\max(l,m)/n`$ 分成至多 1 和以 2 为比的各段。第一个段取 $`R=1`$，其余取各段上界 $`R`$。两窗乘积的变化为 $`O(H^{-80}R^{-10})`$，故总误差

```math
 \ll H^{-80}\sum_{R=1,2,4,\ldots}R^{-8}(H+\log R)^2
 \ll H^{-78}.
```

按 [158](158-rad-lift.md) 和 159 移线，定义

```math
 U_\chi=\sum_{|\Im\rho|\le Ch}
 n^{\rho-1/2}\widehat w(\rho) D(\rho)M(\rho).
```

非平凡零点计重数。单条换窗后的算术和为 $`-U_\chi+O(n^{-4})`$，模长 $`O(\sqrt n H)`$。即使用 $`|c_v|\le1`$ 和 $`O(n^2)`$ 条特征，也能得到

```math
 \boxed{\displaystyle R_w(v)/n=\sum_\chi c_v(\chi)|U_\chi|^2+O(H^{-78}).}
```

## 4. 对原题的一次求和

写 $`A`$ 为题面的对称移位平均，$`T(v)`$ 为 [144](144-triangle-mask.md) 沿用的归一化有限主弧和。置 $`d=(1-\tau)c_n-Ac`$。由 (1)，

```math
 \sum_\chi d(\chi)^2=\frac3{P-1}\left(
 (1-\tau)^2\varphi(n)+\frac1{4L^2}
 \sum_{j=1}^L(\varphi(n-2^j)+\varphi(n+2^j))\right).
```

移位部分平方范数为 $`O(1/(nL))`$。由 $`n/\varphi(n)\ll h`$，它与中心平方范数之比为 $`O(h/L)`$。这不控制它与实际零点平方的内积。

在 Dirichlet GRH 下，由 [139](139-local-root.md)，原题的一个充分条件是对每个充分大的偶数，能选到以上 $`P,\sigma`$ 使

```math
 \sum_\chi d(\chi)(|U_\chi|^2-u)
 \ge (1-\tau)T(n)-AT-1/1152 .
```

任意常数 $`u`$ 均可，因为 $`\sum d=0`$。这个带符号下界仍未证明。

[CommonPrime.lean](../lean/CommonPrime.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.CommonPrime.cross、noMinus、ray、step、middle 检查交叉乘积、既约解和间距，sign、normMass、combine 核验奇偶项及平方系数，pairing 核验有限特征的双线性正交式。完整公式和渐近估计为纸面。原题未证。
