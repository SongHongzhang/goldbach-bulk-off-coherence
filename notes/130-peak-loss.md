# 130 · 哪些偶数接近主弧差的上界

2026-12-14 · [题面](../README.md) · [锐上界](129-arc-peak.md) · [移位周期](004-truncation.md) · [Lean](../lean/PeakLoss.lean)

沿用 129 的 $`H=\log n,\ h=\log H`$。以所有不超过 $`H`$ 的素数为基准，把缺少的和新增的分别记为

```math
 M=\{p\le H:p\nmid n\},\qquad E=\{p>H:p\mid n\},
 \qquad r=h\sum_{p\in M}\frac1p,\quad s=h\sum_{p\in E}\frac1p.
```

本篇 $`M`$ 表示素数集合。令 $`V(X)=U_{B_H}(X)`$ 为 129 的受限正和，$`D(n)=[K_c]-[K_s]`$。定义差额

```math
 \Delta=V(Q)-2C_2-D(n).
```

由 129，$`\Delta\ge-O(h^{-4})`$，沿素数连乘积为 $`O(h^{-4})`$。下文证明对任意趋于无穷的偶数序列，

```math
 \Delta=O(1)\iff r=O(1),\qquad \Delta\to0\iff r\to0.\qquad (1)
```

更具体地，固定 $`B>0`$，在 $`r\le B`$ 上有

```math
 \Delta=h\sum_{p\in M}\frac{F(\log p/h)}p-s+O_B(1/h),
 \qquad F(t)=3-2t-(2-t)\log(2-t)\quad(0\le t\le1).\qquad (2)
```

同样的缺失倒数和，发生在不同的素数范围，代价可以不同。

## 1. 先控制重复计数

在 $`V(Q)`$ 中把 $`d`$ 的质量记为 $`\nu_d=w(d)T_0(Q/d)`$，对这些平方自由数令 $`k_d`$ 为整除 $`d`$ 的缺失素数个数。写 $`m=r/h`$。则

```math
 \sum_d \nu_d k_d\gg hm,\qquad
 \sum_d \nu_d k_d^2\ll h(m+m^2).
```

对第一个不等式，逐个固定 $`p\in M`$，只取 $`d=pe,\ e\le H,\ p\nmid e`$，于是 $`Q/d\ge1`$。因 $`p\ge3`$，删去 $`p\mid e`$ 最多减去 $`\sum_{e\le H}w(e)`$ 的一半。该和为 $`h+O(1)`$，见 [008](008-divisors.md)。对第二个不等式，展开平方后逐个指定一个或两个素数，余因子的和至多 $`U(Q)\ll h`$。

在 $`k_d>0`$ 处用 Cauchy，得到被删掉的质量至少为常数乘 $`hm/(1+m)`$。另一方面 $`s\le1`$，这是因为 $`\sum_{p\mid n}\log p\le H`$。新增素数至多补回 $`\sum_{p\in E}U(Q/p)/(p-1)\ll1`$。由 129 对中心负项的分组及移位下界，

```math
 \Delta\ge c\,hm/(1+m)-O(1)
```

对某个绝对常数 $`c>0`$ 成立。故差额有界必有 $`r=O(1)`$。

## 2. 带重复因子的二阶公式

现在设 $`r\le B`$。记 $`\epsilon_p=-1`$ 于 $`M`$，$`\epsilon_p=1`$ 于 $`E`$。沿用 004 的 $`\rho_p(n)`$，即 $`n`$ 模 $`p`$ 属于 $`\langle 2,-1\rangle`$ 时取该群阶的倒数，否则为零。则

```math
 \begin{aligned}
 \Delta={}&-\sum_{p\in M\cup E}\epsilon_p\frac{V(Q/p)}p
 +\sum_{p\in M}\frac{2V(Q/p)-V(Q/p^2)}{p^2}\\[3pt]
 &-\sum_{\substack{p< q\\p,q\in M\cup E}}
      \frac{\epsilon_p\epsilon_q}{pq}V(Q/(pq))
 +2C_2\sum_{p\in M}\frac{\rho_p(n)}{p-2}
 +O_B(h^{-2}).\qquad (3)
 \end{aligned}
```

这里始终使用同一个 $`B_H`$，即使自变量降到 $`Q/p^2`$ 也不变。证明如下。

**中心。** 令 $`z_p`$ 把函数 $`f(X)`$ 换成 $`f(X/p)`$，$`a_p=1/(p-1)`$。在 129 的分母和中从 $`V`$ 出发，新增素数乘上 $`1+a_p z_p`$，缺失素数乘上

```math
 \frac{1-a_p^2 z_p}{1+a_p z_p}
 =1-(a_p+a_p^2)z_p+a_p^2 z_p^2+
 \frac{a_p^3 z_p^2(1-z_p)}{1+a_p z_p}.
```

分子来自不整除中心的素数的负权。其余 $`p>H`$ 且 $`p\nmid n`$ 的因子 $`1-a_p^2 z_p`$ 可以合计略去 $`O(h/H)`$。所有换元只缩小自变量，对 $`0< X\le Q`$ 的上确界范数为至多 1。只需取 $`p\le Q`$，逆元在这里也可用有限几何和。

因为 $`\sum_{M\cup E}a_p\ll_B 1/h`$，三次及以上的总误差为 $`O_B(h^{-2})`$。具体地，单因子余项范数为 $`O(a_p^3)`$，其余因子范数积有界。展开保留部分，总次数 $`k`$ 的系数绝对值和至多为 $`(3\sum a_p)^k`$，再乘 $`\|V\|_\infty\ll h`$。对缺失素数用 $`a_p+a_p^2=1/p+2/p^2+O(p^{-3})`$。对新增素数把 $`a_p`$ 换为 $`1/p`$ 总共损失 $`O(h/H)`$。从基准减去所得中心值，就有 (3) 的前三项。

**移位。** 用 [001 第 2 节](001-multiples-of-six.md) 的非负奇除数展开。每个移位的奇素因子只能在 $`M`$ 中或大于 $`H`$。全部这些因子的倒数和为 $`O_B(1/h)`$，后半段用该移位的对数预算。因此含至少两个素因子的项总共 $`O_B(h^{-2})`$，这也控制了乘积展开的全部高次项。大于 $`H`$ 的单素数项平均为 $`O(H^{-1/3}+(\log Q)/L)`$，见 129。

对 $`d=1`$ 或 $`d=p\in M`$，记 $`f(1)=1,\ f(p)=1/(p-2)`$，001 的系数为

```math
 g(d)H_Q(d)=2C_2 f(d)+O\big(f(d)\sqrt{d/Q}\big).
```

这是将两种奇偶分母的截断都换成极限，误差用 $`\sum_b \mu^2(b)\sqrt b/\varphi(b)^2<\infty`$。两符号合计的整除频率为 $`\rho_p(n)+O(1/L)`$。这给出最后一项，完成 (3)。

## 3. 位置权与零差额

在 (3) 中保留第一项即可达到 $`O_B(1/h)`$ 精度。对 $`p\le H`$，置 $`t=\log p/h`$，则

```math
 V(Q/p)=h\left(2-t-\int_1^{2-t}(2-t-u)\frac{du}{u}\right)+O(1)
        =hF(t)+O(1).
```

这由 129 第 3 节将上限改为 $`Q/p`$ 得到，余项一致。具体地，先用 $`U(X)=\log X+O(1)`$，扣去一次大素数，二次交集至多 $`O(1)`$，再将对数上限 $`Y-\log p`$ 改成 $`(2-t)h`$。对 $`p>H`$ 则 $`V(Q/p)=(h-\log(p/H))_++O(1)`$，因为 $`Q/p=O(H)`$，超过 $`H`$ 的素因子贡献有界。换为 $`h`$ 的加权代价至多

```math
 O(1/h)+\sum_{p\in E}\frac{\log(p/H)}p
 \le O(1/h)+\frac{|E|}{eH}\ll1/h.
```

这也涵盖了 $`p>Q`$。故 (2) 成立，得到 (1) 的第一个等价。

最后，$`F'(t)=\log(2-t)-1<0`$，故 $`1\le F(t)\le3-2\log2`$。由 129 用过的素数定理，

```math
 s\le\sum_{p\in E}\frac{\log p}{H}
 \le\sum_{p\in M}\frac{\log p}{H}+O(h^{-5}).
```

故 $`r\to0`$ 时 $`s\to0`$，再由 (2) 得 $`\Delta\to0`$。反过来，若 $`\Delta\to0`$，已有 $`r=O(1)`$。于是

```math
 0\le\sum_{p\in M}\left(\frac hp-\frac{\log p}H\right)
 \le\Delta+O_B(1/h).
```

对固定 $`0<\eta<1`$，其中 $`p\le(1-\eta)H`$ 的每一项至少为 $`\eta h/p`$。其余区间内全部素数的 $`h/p`$ 之和趋于 $`-\log(1-\eta)`$。先取上极限再令 $`\eta\downarrow0`$ 即得 (1)。

## 4. 核验范围

[PeakLoss.lean](../lean/PeakLoss.lean) 在 [009](009-marks.md) 的环境严格通过，只用标准三公理。BOC.PeakLoss.weighted、loss 核验加权二阶矩不等式与消去正因子，localFactor、coefficient 核验局部展开的代数，shape、smallLoss 核验位置权下界和远离端点的损失。其余为纸面推导。

这些判据控制原题主弧差接近上界的程度。它们尚未给出实际中心与移位的素数配对差下界。
