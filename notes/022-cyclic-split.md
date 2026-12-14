# 022 · 单个偶数上的反射与最小平方误差

2026-12-14 · [题面](../README.md) · [前一篇](021-shift-projection.md) · [Lean](../lean/CyclicSplit.lean)

[021](021-shift-projection.md) 要求平均的倍数个数趋于无穷。若直接取模数为目标偶数 $`n`$，单位类基准给出 $`n/\varphi(n)`$，而完整奇异级数中还含有不整除 $`n`$ 的素数。这里回到长度恰为 $`n`$ 的区间，用一列 Ramanujan 和扣除局部项。最终的公式适用于**每个**充分大的偶数。

## 1. 结论

写 $`H=\log n`$，$`h=1+\log H`$。在 $`\mathbb Z/n\mathbb Z`$ 上固定代表元 $`1,\ldots,n`$，用平均内积 $`\langle f,g\rangle=n^{-1}\sum_x f(x)g(x)`$。定义

```math
P(x)=\mathbf1_{x\ {\rm prime}}\log x,\quad
v_q(x)=\frac{\mu(q)c_q(x)}{\varphi(q)},\quad
V=\sum_{q\le R}v_q,\quad F=P-V,\qquad
R=\left\lfloor\frac{\sqrt n}{H^B}\right\rfloor.
```

这里 $`c_q`$ 是 Ramanujan 和，$`B`$ 为充分大的固定常数。选择它的依据见第 2 节。与 [011](011-square.md) 的非负平方筛不同，$`V`$ 可以有负值。记 $`F^\vee(x)=F(-x)`$，$`F_\pm=(F\pm F^\vee)/2`$。采用原题的 $`L=L_n`$，令

```math
Af(x)=\frac1{2L}\sum_{j=1}^L (f(x-2^j)+f(x+2^j)),\quad
\mathcal D(f)=\langle f,(1-A)f\rangle
=\frac1{2Ln}\sum_{j=1}^L\sum_x(f(x+2^j)-f(x))^2.
```

沿用 [001](001-multiples-of-six.md) 的主弧系数 $`M(n)`$ 及 [004](004-truncation.md) 的完整奇异级数 $`\mathfrak S`$。对原题的积分实部 $`J(n)`$，纸面结果为

```math
\boxed{\frac{J(n)}n
=\mathfrak S(n)-\frac{M(n)}n
 +\mathcal D(F_+)-\mathcal D(F_-)+o(1).}
\qquad (1)
```

而且

```math
\begin{aligned}
\|F\|^2 &= H-1-\sum_{q\le R}\frac{\mu^2(q)}{\varphi(q)}+o(1)
=\tfrac12H+B\log H+O(1),\\[3pt]
\mathcal D(F_\pm)&=\tfrac14H+O_B(h).
\end{aligned}
\qquad (2)
```

下文还给出一个最小化性质。允许看过素数后，对每个 $`q\le R`$ 选取不同的位移和区间，用这些局部函数逼近 $`P`$。在规定的系数范围内，任何这样的选择比 $`V`$ 至多节省 $`o(1)`$ 的平方误差。

## 2. 允许每个分母挑自己的区间和移位

对整数 $`t`$、整数区间 $`I\subset[1,n]`$，先把 $`v_q(x-t)`$ 中的 $`x-t`$ 当作整数，暂不模 $`n`$。给定常数 $`A_0,C>0`$，取 $`B`$ 足够大，则

```math
\sum_{q\le R}\ \sup_{I,t}
\left|\frac1n\sum_{x\in I}F(x)v_q(x-t)\right|
\ll H^{-A_0-C}.
\qquad (3)
```

下面给出证明。令 $`w_q(t)=\mu^2(q)c_q(t)/\varphi(q)^2`$。对于素数端，先以 $`|I|w_q(t)`$ 代替 $`\sum_{x\in I}P(x)v_q(x-t)`$，其中 $`|I|`$ 表示整数个数。这个主项来自对模 $`q`$ 的单位类取均值。事实上局部函数 $`v_p`$ 在 0 处为 $`-1`$，其余处为 $`1/(p-1)`$，在单位类上平移后的均值为

```math
\begin{cases}
1/(p-1),&p\mid t,\\[3pt]
-1/(p-1)^2,&p\nmid t.
\end{cases}
```

为控制总误差，取 $`E_d`$ 为区间内模 $`d`$ 的任一既约类上 $`P`$ 之和与 $`|I|/\varphi(d)`$ 的最大绝对差，区间也取最大。由 [Bombieri–Vinogradov 定理](https://arxiv.org/pdf/2510.10853#page=1)，给定 $`K`$ 后将 $`B`$ 取得足够大，有 $`\sum_{d\le R}E_d\ll_K nH^{-K}`$。

说明端点的处理。只需对前缀估计再相减。若只用定理的固定端点版，先在 $`[n/H^T,n]`$ 按步长 $`n/H^T`$ 布网，$`T`$ 可取比所需对数幂大 5。用 $`\pi`$ 计数，网点之间每个模数付出的误差为 $`O(n/(dH^T)+1+n/(\varphi(d)H^T))`$，初段也用同一界。把每个网点的定理误差选小到能吸收网点数，再分部求和引入 $`\log x`$，并用素数定理替换总量。由于 $`B`$ 可以依赖 $`K,T`$，最小网点也有足够的模数范围。

将 $`c_q(x-t)`$ 展开为 $`\sum_{d\mid q}d\mu(q/d)\mathbf1_{x\equiv t\bmod d}`$。非既约类中仅可能有整除 $`d`$ 的素数，总代价每类至多 $`H`$。设 $`\tau`$ 是约数函数。对每个 $`q`$ 先取上确界后再求和，绝对误差之和至多

```math
\begin{aligned}
&\sum_{q\le R}\frac{\mu^2(q)}{\varphi(q)}
 \sum_{d\mid q}d(E_d+H)\\[3pt]
&\qquad\ll Hh\sum_{d\le R}(E_d+H).
\end{aligned}
```

这里把 $`q`$ 写成 $`dk`$，用 $`d/\varphi(d)\ll h`$ 及 $`\sum_{k\le R}\mu^2(k)/\varphi(k)\ll H`$。后者见 [008 第 3 节](008-divisors.md)。

再看模型端。对 $`v_r(x)v_q(x-t)`$ 取一个完整周期的平均，结果恰为 $`\mathbf1_{q=r}w_q(t)`$。若两个平方自由指标不同，某个素数上只有一个均值零的因子。相同则逐素数核算，两个局部因子乘积在全体类上的均值正好是刚才的两种值。

用除数展开逐项比较任意区间与周期均值。两条同余式的公共解为空或一个等差数列，计数偏差至多 1。展开 $`v_q`$ 的绝对系数和至多 $`\tau(q)q/\varphi(q)\ll h\tau(q)`$。故所有 $`q,r\le R`$ 上即使分别取区间与位移的上确界，总误差仍至多

```math
O\left(h^2\left(\sum_{q\le R}\tau(q)\right)^2\right)
=O(h^2R^2H^2).
```

两次主项相同。取 $`K>A_0+C+5`$，再加大 $`B`$ 令 $`2B>A_0+C+5`$，除以 $`n`$ 即得 (3)。

## 3. 最小化性质

取任意实权

```math
G(x)=\sum_{q\le R}\sum_i a_{qi}\mathbf1_{I_{qi}}(x)v_q(x-t_{qi}),
\qquad \sum_i|a_{qi}|\le H^C\quad(\text{每个 }q).
```

各内和有限，选择可以依赖 $`P`$。由于 $`P-G=F+(V-G)`$，由 (3) 得到一致的等式

```math
\boxed{\|P-G\|^2=\|F\|^2+\|V-G\|^2+O(H^{-A_0}).}
\qquad (4)
```

这同时给出近似最优者的稳定性。任何达到 $`\|F\|^2+o(1)`$ 的权都必须满足 $`\|V-G\|=o(1)`$。

取 $`t=0`$ 及整个区间，第 2 节的模型计算给 $`\|V\|^2=\sum_{q\le R}\mu^2(q)/\varphi(q)+o(1)`$。素数定理分部求和给 $`\|P\|^2=H-1+o(1)`$，而 $`\langle F,V\rangle=o(1)`$。这就证明 (2) 的第一行。以下可固定 $`A_0=C=2`$，并固定相应的 $`B`$。

## 4. 回到模 n 的圆上

固定 $`s=0`$ 或 $`s=\pm2^j`$，$`1\le j\le L`$。令 $`T_s f(x)=f(s-x\bmod n)`$，仍取 $`1,\ldots,n`$ 为代表。对于 $`x\in[1,n]`$，$`x+T_s{\rm id}(x)`$ 的取值中有 $`n+s`$，其余至多一个。具体地，可按下表分割，每个和数所对应的 $`x`$ 构成一个整数区间。

| 条件 | 主要和数 | 另一和数 | 另一段的长度 |
| --- | --- | --- | --- |
| $`s>0`$ | $`n+s`$ | $`s`$ | $`s-1`$ |
| $`s=0`$ | $`n`$ | $`2n`$ | $`1`$ |
| $`s<0`$ | $`n+s`$ | $`2n+s`$ | $`1-s`$ |

因此 $`T_sV`$ 分成两段平移之和，因 $`v_q`$ 是偶函数，每段可用 (3)。$`T_s`$ 是对合，故 $`\langle F,T_s V\rangle=\langle V,T_s F\rangle=o(1)`$。对 $`V`$ 的自配对用第 2 节的模型计算，得到

```math
\langle V,T_s V\rangle=\sum_{q\le R}w_q(n+s)+o(1)
=\mathfrak S(n+s)+o(1).
\qquad (5)
```

第一步中另一段长至多 $`1+\sqrt n`$，对周期主项只损失 $`O(H/\sqrt n)`$，因为 $`\sum_{q\le R}|w_q(t)|\ll H`$ 对所有整数 $`t`$ 成立。区间计数误差已在第 2 节求和。

第二步的尾界对非零 $`|m|\le 2n`$ 一致。具体地，

```math
\sum_{q>R}|w_q(m)|
\le R^{-1/2}
 \prod_{p\mid m}\left(1+\frac{\sqrt p}{p-1}\right)
 \prod_{p\nmid m}\left(1+\frac{\sqrt p}{(p-1)^2}\right)
\ll R^{-1/2}\exp(O(\sqrt H)).
```

第二个乘积绝对收敛，第一个用 $`m`$ 至多有 $`O(H)`$ 个不同素因子且第 $`i`$ 个至少为 $`i+1`$。完整乘积按 $`p\mid m`$ 与否正好给出奇异级数。

记 $`R_n(m)`$ 为 [001](001-multiples-of-six.md) 的冻结全圆系数。删去跨界段与小素数端点，总误差至多 $`O((\sqrt n+n^{1/3}+1)H^2)`$。所以

```math
\langle F,T_s F\rangle
=R_n(n+s)/n-\mathfrak S(n+s)+o(1).
\qquad (6)
```

把 $`s=0`$ 与其余移位的平均相减，左边为 $`\langle F,(1-A)F^\vee\rangle=\mathcal D(F_+)-\mathcal D(F_-)`$。右边用 [004](004-truncation.md) 的移位主弧等式和 [007](007-clip.md) 的小截断估计，得到 (1)。此处始终保留中心截尾。

## 5. 为什么两个大项都要保留

由 (6)、[003 第 2 节](003-energy.md) 的上筛和 $`\mathfrak S(n+s)\ll h`$，两项之差为 $`O(h)`$。两项之和正好是 $`\mathcal D(F)`$，这是由于反射保持平移差的平均平方。

为计算后者，只需 $`\langle F,AF\rangle=O(1)`$。用普通平移 $`x\mapsto x+s\bmod n`$ 代替反射，仍将跨界处分两段，(3) 及 (5) 的计算给出，若 $`s=\pm2^j`$，

```math
\frac1n\sum_x F(x)F(x+s)
=\frac1n\sum_x P(x)P(x+s)-\mathfrak S(|s|)+o(1).
```

这里 $`\mathfrak S(|s|)`$ 是常数。对于素数乘积，跨界项为 $`o(1)`$，其余同样用 003 的大筛。先删掉一端不超过 $`n^{1/3}`$ 的项，剩余两端对每个小奇素数都禁用两个不同的类，因为差是 2 的幂。003 的乘积下界里只剩素数 2 造成的常数损失，得到 $`O(n/H^2)`$ 对，故归一化加权和为 $`O(1)`$。现在由 $`\mathcal D(F)=\|F\|^2+O(1)`$ 及两项之差的上界即得 (2)。

要推出冻结结论，证明对某个固定 $`\eta>0`$ 和每个充分大的偶数有

```math
\mathcal D(F_-)-\mathcal D(F_+)
\le \mathfrak S(n)-M(n)/n+1/1152-\eta
```

就足够。由 (2) 单独去估计任一项要付出约 $`(\log n)/4`$，而 (4) 说明在此范围内用更多的局部平移改进平方逼近也没有这个量级的余地。接下来要利用两项共用的同一组素数，检查残差在更长除数上的结构。

## 6. 核验范围

[CyclicSplit.lean](../lean/CyclicSplit.lean) 在 Lean 4.36.0 与同 [009](009-marks.md) 的 Mathlib 下严格通过，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/CyclicSplit.lean
```

| 定理 | 已核验范围 |
| --- | --- |
| BOC.CyclicSplit.signed | 两项平方差等于配对 |
| BOC.CyclicSplit.total | 等范数时两项的平方和 |
| BOC.CyclicSplit.removeModel | 从两条混合误差界到残差配对 |
| BOC.CyclicSplit.primeFactor | 局部乘积均值的两种化简 |
| BOC.CyclicSplit.halves | 从和及差恢复两个量的误差 |
| BOC.CyclicSplit.stability | 给定交叉项界的最小平方误差恒等式 |

区间分割、素数分布、筛法与全部渐近公式为纸面推导，尚未证明上面的充分条件。
