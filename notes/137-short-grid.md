# 137 · 任意短等差段上的配对均方

2026-12-14 · [题面](../README.md) · [光滑特征和](134-mod-pair.md) · [剩余类均方](135-mod-square.md) · [Lean](../lean/ShortGrid.lean)

假设 Dirichlet GRH。记 $`H=\log X,\ h=\log H`$，用 [135](135-mod-square.md) 的全部有序素数对计数，写

```math
 E(v)=R(v)/v-\mathfrak S(v).
```

在 $`[X/2,5X/2]`$ 内任取 $`B`$ 项全偶等差数列 $`v_k=t+Wk,\ 0\le k< B`$，公差 $`W>0`$。本篇的纸面结论是

```math
 \sum_{0\le k< B}|E(v_k)|^2\ll H^3\sqrt B .\qquad (1)
```

不再要求 $`B`$ 与 $`X/W`$ 同阶。特别地，对 $`(X,2X]`$ 内的任意全偶等差段，违反题面下界的数目至多是 $`O(H^3\sqrt B)`$。对普通短区间内没有哥德巴赫表示的例外数，这种量级有经典先例，参见[短区间结果的文献回顾](https://hexagonmath.org/pdf/2611.01316v2#page=1)。这里需要估计带权误差本身及其移位，下面给出直接推导。

## 1. 平滑截取指标

取实光滑函数 $`\psi`$，在 $`[0,1]`$ 恒为 1，支撑在 $`[-1/50,1+1/50]`$。可设 $`B\ge16`$，更短时用 [003](003-energy.md) 的 $`E\ll h`$ 即可。因此 $`W(B-1)\le2X`$，扩大到光滑支撑后 $`X/4< v_k<3X`$。令

```math
 T(\theta)=\sum_{k\in\mathbb Z}\psi(k/B)E(v_k)e(k\theta).
```

只在权非零处求值。将证明

```math
 \|T\|_1\ll H,\qquad \|T\|_\infty\ll H^2\sqrt B .\qquad (2)
```

范数取在单位圆上。由 Parseval，$`\sum_k|\psi(k/B)E(v_k)|^2\le\|T\|_1\|T\|_\infty`$，立即得到 (1)。

先证第一式。对支撑及二阶以内导数一致有界的光滑函数 $`f`$，$`\sum_j f((j-c)/L)e(j\theta)`$ 的积分绝对值范数一致有界。$`L<1`$ 时直接数项，$`L\ge1`$ 时用两次差分得上界 $`O(L(1+L\|\theta\|)^{-2})`$，其中 $`\|\theta\|`$ 为到最近整数的距离。把指数的步长改为任一非零整数，范数不变。

在 $`R(v_k)/v_k`$ 部分，用 $`X^{-1}\big(\sum_p\log p\,g(p/X)e(p\alpha)\big)^2`$ 的傅里叶系数表示 $`R(v_k)/X`$，其中 $`g`$ 同 [134](134-mod-pair.md)。外层积分取绝对值后，素数和平方积分除以 $`X`$ 为 $`O(H)`$。内层关于 $`k`$ 的多项式有相位 $`\theta-W\alpha`$，权函数为 $`\psi(x)/(t/X+xWB/X)`$，满足上述一致条件。这给出所需的 $`O(H)`$。

对 $`\mathfrak S(v_k)`$ 部分，用 [004](004-truncation.md) 的 $`2C_2\sum_{d\mid v_k}f(d)`$，$`d`$ 限奇平方自由数，$`f(d)=\prod_{p\mid d}1/(p-2)`$。每个 $`d`$ 的合格指标为空或一条子数列，改用子数列的指标后上述积分范数仍为 $`O(1)`$。再用 $`\sum_{d\le3X}f(d)\ll H`$，完成第一式。

## 2. 在同一有理相位上比较两项

写 $`\theta=a/q+\beta`$，分数既约，取 $`q\le\sqrt B,\ |\beta|\le2/(q\sqrt B)`$。令

```math
 \lambda=WB/X,\quad U=1+B|\beta|,\qquad qU\le3\sqrt B .
```

当 $`(q,W)=1`$ 时取整数 $`b,d_0`$ 满足 $`bq+d_0 W=1`$。定义

```math
 C(\theta)=
 \begin{cases}
 \displaystyle B\,\mathfrak S_W(t)
  \frac{\mu^2(q)}{\varphi(q)^2}e(-a d_0t/q)
  \int\psi(x)e(B\beta x)\,dx,&(q,W)=1,\\[3pt]
 0,&(q,W)>1.
 \end{cases}
```

我们将分别从 $`T`$ 的两部分扣掉 $`C(\theta)`$。

先看奇异级数。令 $`l=(d,W),\ r=d/l`$。要求 $`l\mid t`$，其余条件是 $`k\equiv-t W^{-1}\bmod r`$。按模 $`q`$ 再分，得到 $`q/(q,r)`$ 条模 $`[q,r]`$ 的子数列。每条上平滑振幅 $`\psi(k/B)e(\beta k)`$ 的求和与积分主项之差为 $`O(U)`$，由总变差界即得。所有 $`d\le3X`$ 的总误差为 $`O(qUH)`$。各子数列的有理相位相加后，只有 $`q\mid r`$ 留下主项，系数为 $`e(-a d_0t/q)/r`$。这个条件自动要求 $`q`$ 平方自由且与 $`W`$ 互素。

把主项延至全部 $`d`$。尾部代价至多

```math
 \ll B\sum_{l\mid W} f(l)\sum_{r>3X/l}\frac{f(r)}r
 \ll \frac B X\sum_{l\mid W} l f(l)\ll BW/X .
```

这里 $`f`$ 在不合格指标上取零。由展开 $`r f(r)`$ 有 $`\sum_{r\le x}r f(r)\ll x`$，见 [001](001-multiples-of-six.md)。末和的素因子 $`1+p/(p-2)`$ 在 $`p\ge5`$ 时至多为 $`p`$，单独计 3 即可。无 $`q\mid r`$ 条件时的乘积是 $`\mathfrak S_W(t)`$。强制加入一个 $`p\mid q`$，乘积的比为

```math
 \frac{1/(p(p-2))}{1+1/(p(p-2))}=\frac1{(p-1)^2}.
```

因此奇异级数部分的确为 $`C(\theta)+O(H\sqrt B)`$。

## 3. 素数配对的线性项和二次项

对 $`z>0`$ 取

```math
 f_0(z)=z^{-1}\psi((z-t/X)/\lambda)e(B\beta(z-t/X)/\lambda),
 \quad
 |\widehat f_0(u)|\ll_j \lambda(1+|\lambda u-B\beta|)^{-j}.
```

支撑外补零。设 $`D=Wq\le X`$。删掉一端整除 $`D`$ 的素数，全部和数归一化后的总损失为 $`O(BH\log(D)/X)=O(H^2)`$。在模 $`W`$ 的单位类 $`r`$ 上取向量

```math
 S_r(u)=\sum_{\substack{p\equiv r\bmod W\\(p,D)=1}}
  (\log p)g(p/X)e(ap/D+up/X).
```

沿用 135 的配对 $`P_t`$，由反演，剩下的素数部分是

```math
 \frac{e(-at/D)}X\int_{\mathbb R}\widehat f_0(u) P_t(S(u))\,du .
 \qquad (3)
```

和 135 一样，把模 $`D`$ 的单位类先减掉积分主项，再合并回模 $`W`$。这次在整个积分区间都保留合并后的主向量 $`V`$。若 $`(q,W)>1`$ 则 $`V=0`$，否则

```math
 V_r(u)=XF(u)\frac{\mu(q)}{\varphi(Wq)}e(abr/W).
```

代入 (3)，由 $`e(abt/W-at/D)=e(-a d_0t/q)`$ 和支撑上 $`(g*g)(z)=z`$，所得正是 $`C(\theta)`$。事实上积分部分留下 $`\lambda\int\psi(x)e(B\beta x)\,dx`$，而 $`X\lambda/W=B`$。

记 $`Z=S-V`$。由 134 式 (2)、(3) 的积分估计及每行至多 $`q`$ 个细类，对 $`1\le T_0\le X^2`$ 有

```math
 \int_{-T_0}^{T_0}\|Z(u)\|_2^2\,du\ll qXH^2 T_0.
```

先取 $`|u|\le2U/\lambda`$，再向外二进求和。在外层 $`|\lambda u-B\beta|\ge\lambda|u|/2`$。当 $`2U/\lambda<1`$ 时从 1 开始也只改变常数，因为 $`\lambda\le3`$。$`U/\lambda\ll X`$，$`|u|>X^2`$ 时用任意高阶衰减和平凡界。故

```math
 \frac1X\int |\widehat f_0(u)|\,\|Z(u)\|_2^2\,du\ll qH^2 U .
 \qquad (4)
```

这控制双误差。对单误差，先利用主向量在高频很小。令 $`A_q=0`$ 若 $`(q,W)>1`$，其余情形令 $`A_q=1/\varphi(q)^2`$。因 $`F(u)\ll(1+|u|)^{-1}`$，

```math
 \frac1X\int|\widehat f_0(u)|\,\|V(u)\|_2^2\,du
 \ll \frac{X A_q}{\varphi(W)}\frac{\lambda}{U}
 \ll \frac{Bh A_q}U .\qquad (5)
```

确实，$`U\ge2`$ 时在 $`|u|\le(U-1)/6`$ 处有 $`|\lambda u-B\beta|\ge(U-1)/2`$，其余位置积分 $`(1+|u|)^{-2}`$ 的尾部即可。$`U<2`$ 时直接积分。

将 $`P_t(V+Z)`$ 展开，用 $`r\mapsto t-r`$ 的部分置换界和加权 Cauchy，两个交叉项各至多为 (4)、(5) 右侧乘积的平方根，即

```math
 \ll H\sqrt{Bh q A_q}\ll H^2\sqrt B ,
```

因为 $`q/\varphi(q)^2`$ 有界，逐个素数幂比较即可。双误差则用 $`qU\le3\sqrt B`$。这证明了 (2) 的第二式及 (1)。相位先在细类上合并尤为重要，逐条估计 $`q`$ 个子数列的线性项会浪费主向量中的 $`1/\varphi(q)`$。

## 4. 回到原题

对 $`X< v_k\le2X`$ 的全偶数列，按 $`L_{v_k}`$ 至多分为两段。每个固定平移仍为同长度数列，故由 (1) 和 Jensen，

```math
 \sum_{0\le k< B}|E(v_k)-AE(v_k)|^2\ll H^3\sqrt B .
```

由 135 第 5 节，违反下界的点数满足同一个上界。这也说明对任何预先选好的 $`b`$ 项，中心减移位的绝对误差平均至多为 $`O(H^{3/2}B^{1/4}/\sqrt b)`$。当 $`B`$ 很大而 $`b=1`$ 时，估计没有逐点节省。

[ShortGrid.lean](../lean/ShortGrid.lean) 在 [009](009-marks.md) 的环境严格通过，仅标准三公理。BOC.ShortGrid.paired 核验配对展开，twist 和 split 核验逼近与分段的不等式，weighted 和 moment 核验有限加权 Cauchy 及一阶到二阶矩比较，factor 核验局部比值。分析部分及原题上的推论尚在纸面层面。
