# 578 · 带小余类条件的素数倒数和

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightBluetail.lean)

为越过 [577](577-height-silkie.md) 的乘积截点，先固定其中一枚素数 $`p`$。取 $`p\le Q\le p^{26/25}`$、任意子区间 $`I\subset[Q,2Q]`$、$`1\le d\le p^{1/1000}`$、$`(b,d)=1`$。令 $`e_p(x)=\exp(2\pi i x/p)`$，横线表示模 $`p`$ 的逆元。

**纸面引理。** 对每个 $`p\nmid a`$，有

```math
 \boxed{\left|\sum_{\substack{q\in I,\ q\ {\rm prime}\\q\equiv b\bmod d,\ q\ne p}}
 (\log q)e_p(a\bar q)\right|\ll Qp^{-1/50}.} \qquad (1)
```

素变量 Kloosterman 和的背景见 [Baker](https://www.impan.pl/shop/en/publication/transaction/download/product/82065#page=1)，倒数集的加法性质见 [Bourgain 与 Garaev](https://arxiv.org/abs/1309.1124)。以下直接给出本范围的证明，包括短余类和任意区间截断。

## 1. 两个四次矩

先看 $`K(c,f)=\sum_{x\ne0}e_p(c x+f\bar x)`$，求和在素域中。由正交性，

```math
 \sum_{c,f}|K(c,f)|^4\le3p^4 .
```

因为若两对数的和相同、倒数和也相同，且和非零，则乘积相同，每对至多有两个有序解。和为零另计至多 $`(p-1)^2`$ 组。若 $`f\ne0`$，同时把 $`c,f`$ 乘以 $`u,u^{-1}`$ 不改和值，有 $`p-1`$ 个不同参数对，故 $`|K(c,f)|\ll p^{3/4}`$。

再取整数区间 $`J\subset[1,2M]`$，$`2M< p`$。记 $`E(J)`$ 为四元组 $`\bar x+\bar y=\bar z+\bar w`$ 在模 $`p`$ 意义下的解数。则

```math
 E(J)\le p^{o(1)} M^2\left(1+\frac{M^{3/2}}{\sqrt p}\right). \qquad (2)
```

固定非零的倒数和 $`s`$。用抽屉原理找 $`1\le b_0\le\lfloor\sqrt{pM}\rfloor`$ 与 $`0<|a_0|\ll\sqrt{p/M}`$，使 $`a_0\equiv b_0s\bmod p`$。于是

```math
 a_0xy-b_0(x+y)=kp,\qquad
 (a_0x-b_0)(a_0y-b_0)=b_0^2+a_0kp .
```

第一式给 $`|k|\ll M^{3/2}/\sqrt p`$。第二式右端模 $`p`$ 非零，且绝对值是 $`p`$ 的固定幂以内。正负约数合计至多 $`p^{o(1)}`$，给出固定 $`k`$ 的解数界。将非零和的最大重数乘以有序对总数，另加零和的 $`O(M^2)`$，得到 (2)。

## 2. 分离素数权

用 von Mangoldt 权，去掉指数至少为二的素数幂的代价 $`O(\sqrt Q\log^2 Q)`$。本节用 $`\star`$ 表示乘法卷积。置 $`T=p^{1/10}`$，用

```math
 \Lambda=\Lambda_{\le T}+\mu_{\le T}\star\log
 -\mu_{\le T}\star\mathbf1\star\Lambda_{\le T}
 +\mu_{>T}\star\mathbf1\star\Lambda_{>T}.
```

这由 $`\mathbf1\star\Lambda=\log`$ 和 $`\mu\star\mathbf1`$ 为乘法卷积单位直接展开。首项无贡献。

中间两项的短变量 $`m\le T^2`$，系数至多 $`p^{o(1)}`$。固定它以后，另一变量 $`n`$ 在一个区间的一个模 $`d`$ 余类中，若 $`(m,d)>1`$ 则无解。取 $`n=n_0+dj`$。每个完整周期的去零指数和为 $`-1`$，周期数 $`O(1+Q/p)`$。不足一周期的部分按 $`j`$ 作有限 Fourier 展开，区间的归一系数绝对和 $`O(\log p)`$，这是几何级数界逐频求和。变量改回 $`n`$ 后，用第 1 节的完整和界。多出的对数以分部求和吸收。两项合计

```math
 \ll p^{1/5+o(1)}(p^{3/4}+Q/p)\ll Qp^{-1/50}.
```

## 3. 两个长变量

末项合并 $`\mu_{>T}\star\mathbf1`$ 为一个变量，与 $`\Lambda_{>T}`$ 分开。分成二进区间，长度参数 $`M\le N`$ 满足

```math
 MN\asymp Q,\quad p^{1/10}\ll M\ll p^{13/25},\quad N\ll p^{47/50}.
```

各系数至多 $`p^{o(1)}`$。把 $`mn\equiv b\bmod d`$ 拆成至多 $`d`$ 对余类，吸收到两边的系数。对每个 $`n`$，$`mn\in I`$ 在 $`m`$ 上只切一个区间。用模 $`p`$ 的 Fourier 展开，其频率 $`j`$ 的系数模至多 $`O(1/(1+|j|))`$，取最小绝对代表元。依赖 $`n`$ 的部分归入其系数，$`e_p(jm)`$ 归入另一边。因此只要估计任意有界分离系数的完整盒，代价是一个对数因子。

设盒和为 $`S=\sum\alpha_m\beta_n e_p(a\bar m\bar n)`$。对 $`n`$ 用 Hölder 后，把 $`a\bar n`$ 扩到全域。因为 $`2N< p`$ 对充分大 $`p`$ 成立，这些频率互异。由正交性和 (2)，

```math
 \frac{|S|^4}{(MN)^4}\le p^{o(1)}
 \frac p{MN}\frac{E(J)}{M^3}
 \ll p^{o(1)}\left(\frac1M+\sqrt{\frac Mp}\right)
 \ll p^{-1/10+o(1)}.
```

取四次根，再付 $`d\le p^{1/1000}`$ 及所有对数代价，因 $`1/40-1/1000>1/50`$，得 (1)。

**边界。** 所用的余类、端点、非零频率均可随 $`p`$ 改变。不能任意改变素数 $`q`$ 上的系数。下一步按 $`q`$ 分短段，固定余因子的余类和区间长度，单独处理 $`p\mid v`$ 的退化，再核对全部短段的总损失。

Lean 核验倒数关系、二次根、整数因式分解、非零性及四次矩中的指数账。正交计数、抽屉原理、约数界、卷积和 Fourier 估计为纸面证明。
