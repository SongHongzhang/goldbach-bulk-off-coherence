# 535 · 每个指定中心上，只平均一端就能恢复全部余类的主项

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightShama.lean)

用 [534](534-height-kokako.md) 的 $`W`$、$`A\ge1`$ 和 $`\mathcal R_c,K_c`$。以下不再去掉任何中心或步长。取

```math
 z=\exp(H^{1/3}/h^2),\qquad
 \Omega_r=\{1\le x\le4X:x\equiv r\bmod W,\ p\mid x\Rightarrow p>z\},
```

其中 $`p`$ 指素数，$`r`$ 为单位类。把 $`P(x)=[x\text{ prime}]\log x`$ 限在这些集合的并上，其他位置为零。用 $`U(x)`$ 表示所在集合内 $`P`$ 的算术平均，集合外也取零。写

```math
 [F,G]_{r,l;v}=\sum_{\substack{x+y=v\\ x\in\Omega_r,\ y\in\Omega_l}}F(x)G(y).
```

**纸面结论。** 对每个 $`X/3\le v\le3X`$ 的偶数及每个 $`(r,l)\in\mathcal R_{v\bmod W}`$，令 $`J=v\mathfrak S(v)/K_{v\bmod W}`$，$`E=XWH^{-A}/\varphi(W)^2`$。有

```math
 [P,U]_{r,l;v},\quad[U,P]_{r,l;v},\quad[U,U]_{r,l;v}
 \quad\text{均为}\quad J+O_A(E). \qquad (1)
```

所以令 $`F=P-U`$，逐类精确到同一误差有

```math
 \boxed{[P,P]_{r,l;v}-J=[F,F]_{r,l;v}+O_A(E).} \qquad (2)
```

与 [210](210-rough-prefix.md)、[211](211-rough-gauge.md)、[233](233-pair-mean.md) 比较，这里不要求接近平方根的除数坐标。改为保留模 $`W`$ 的每个端点类、任意指定和数及小于步长的误差。两表用同一套 $`\Omega_r`$，不按和数重算平均。

## 1. 两端各自的置换

在 $`\Omega_r`$ 上把一端的向量作全部置换的平均，逐点恰为 $`U`$。按矩阵作用，平均对一个位置的指标求和，固定另一个位置不动。设 $`m_r=|\Omega_r|`$，$`D_r=m_r I-\mathbf1\mathbf1^{\mathsf T}`$。则 $`D_r^2=m_rD_r`$，且

```math
 (D_r P)(x)=\sum_{u\in\Omega_r}(P(x)-P(u))=m_r F(x).
```

整数矩阵作用和后续的实数归一分开。对端点指标的定和矩阵 $`A_v`$ 作用两次，得到 $`D_r A_v D_l`$，这里取 $`A_v`$ 的相应矩形块。所得矩阵的行列和严格为零。不要求先在素数对本身的图上找闭路。此处扩充了可用位置，这与 [526](526-height-finfoot.md) 的容量问题不同。

## 2. 筛到 z，保留指定余类

设 $`\mathcal P`$ 为不超过 $`z`$ 且不整除 $`W`$ 的素数。写

```math
 G=\prod_{p\in\mathcal P}(1-1/p)^{-1},\qquad
 B=\frac W{\varphi(W)}G.
```

由 Mertens 乘积，$`1\le G\le B\ll H^{1/3}`$。以下三个计数都只需初等容斥和 [490 第 1 节](490-height-kittiwake.md) 的素数定理。截在相邻的一奇一偶两层，层数为 $`\lfloor C_A h\rfloor`$ 及其后一层。每个模数为 $`Wd`$，$`d`$ 是所选素数的积。因 $`\log(Wd)\le\log W+O_A(H^{1/3}/h)`$，最终不超过该节的 $`\log D`$。

每个素数的禁类密度至多 $`2/p`$，密度和 $`O(h)`$。用 Bonferroni 上下界，乘积主项的绝对截尾误差至多相应层的初等对称和，至多 $`(O(h))^k/k!`$。取 $`C_A`$ 足够大，可压到 $`H^{-A-10}`$。整数计数时，对每个选择至多有 $`2^k`$ 种禁类组合，全部取整误差合计 $`\le D 2^{O_A(h)}`$。素数计数时每个素数只禁一类，定理中的指数误差乘 $`D`$ 仍可略。于是

```math
 m_r=\frac{4X}W\left(G^{-1}+O_A(H^{-A-10})\right),\qquad
 \sum_{x\in\Omega_r}P(x)=\frac{4X}{\varphi(W)}(1+O_A(H^{-A-10})).
```

第二式仅需模 $`W`$ 的素数定理，去掉 $`x\le z`$ 的代价也可略。因此在集合内 $`U=B(1+O_A(H^{-A-9}))`$。

## 3. 固定一条线的两个计数

先数双端均在集合内的边。模 $`W`$ 只指定 $`x\equiv r`$，其他每个 $`p\in\mathcal P`$ 禁止 $`0,v`$。于是边数为

```math
 \frac vW\left(\prod_{p\in\mathcal P}\left(1-\frac{2-b_p}p\right)+O_A(H^{-A-10})\right),
 \qquad b_p=[p\mid v].
```

再数左端带素数对数权、右端仍在集合内的边。只需对 $`p\nmid v`$ 加上 $`x\not\equiv v\bmod p`$，因为左端素数已大于 $`z`$。得到

```math
 \frac v{\varphi(W)}
 \left(\prod_{p\in\mathcal P}\left(1-\frac{1-b_p}{p-1}\right)+O_A(H^{-A-10})\right).
```

这里须核例外特征。记可能的导子为 $`d_0`$，$`f=d_0/(d_0,W)>H^{2A+30}`$。若 $`d_0\mid Wd`$，则 $`f\mid d`$，对主尺度 $`v/\varphi(W)`$ 的相对代价，连两道截点都计入，为

```math
 \ll\sum_{\substack{f\mid d\\p\mid d\Rightarrow p\in\mathcal P}}\frac{\mu^2(d)}{\varphi(d)}
 \le \frac{G}{\varphi(f)}\ll \frac{H^{1/3}h}f.
```

当 $`f`$ 不能整除允许的平方自由积时直接为零。否则用 $`f\le D`$。去掉小端素数在全部选择中至多多花 $`O(D z H)`$。

双端计数乘 $`B^2`$，单端计数乘 $`B`$，各素数的局部因子都变为

```math
 \left(1-\frac{2-b_p}p\right)\left(\frac p{p-1}\right)^2
 =\left(1-\frac{1-b_p}{p-1}\right)\frac p{p-1}
 =1+\frac{p b_p-1}{(p-1)^2}.
```

遗漏 $`p>z`$ 的积为 $`1+O(H/z)`$，因为整除 $`v`$ 的至多 $`O(H)`$ 个。全积至多 $`O(h)`$。使用 534 第 3 节的局部恒等式就得 (1)，交换两端给另一式。展开乘积即得 (2)。

## 4. 原题中仍需证明的方向

记 $`V(v)=\sum_{r,l}[F,F]_{r,l;v}`$，仅取可用类。即使各块乘任意模至多一的系数，总误差也仅为 $`O_A(XhH^{-A})`$。不加系数时主项和为 $`v\mathfrak S(v)`$。在 $`X\le n\le2X`$ 及其 [484](484-height-lorikeet.md) 小表上，原来的素数下端与上端和这里的差只影响 $`O(\sqrt X)`$ 个位置，另有 [491](491-height-pratincole.md) 的统一换权误差。故取 $`A\ge2`$，在 [518 式 (3)](518-height-coucal.md) 中可将 $`Z`$ 换成 $`V`$，即仍须找到至少一个保留步长使

```math
 \Delta_n V-\Delta_{n-s}V\ge
 -s\big(\mathfrak S(n)-a_0(n)+1/2304\big)-o(s).
```

其中 $`\Delta_t`$ 表示中心减去其正负幂移位平均。两端同时置换取独立平均能恢复主项，却没有给出原来那一对排列的方向。下一步在真实筛后位置上计算 $`D_r A_v D_l`$ 的全部整不变因子，核对各个地方还保留了多少和该方向有关的信息。

Lean 核验去均值、整数中心化、复合作用、两种局部因子和偏差代数。筛、数论输入、共同集合与归约为纸面证明。
