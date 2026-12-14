# 043 · 缺失素因子随实零点变化

2026-12-14 · [题面](../README.md) · [前一篇](042-one-missing.md) · [Lean](../lean/DivisorMoment.lean)

[042](042-one-missing.md) 能对固定素因子使用保留比例的下界。素因子越大，负修正越小。本篇用一个指数矩同时控制截去的除数和靠近截断的除数，把主弧的**绝对误差**压低。再直接对所选的等差数列平均，每个移位的共同素因子都落在两个素数之内。

## 1. 必要条件

设 $`\xi`$ 为导子 $`d`$ 的偶实本原特征，$`\beta<1`$ 是实零点，$`p`$ 是 $`d`$ 的任一奇素因子。以下沿 $`d\to\infty`$、$`\beta\to1`$ 的序列讨论，定义

```math
 B=\log\frac1{1-\beta},\qquad k=\log B,\qquad t=\log k,
 \qquad G_c(B)=\frac{2B}{k}(t-c).
```

**若冻结命题成立**，且对某个固定 $`c>1`$ 有 $`\log\log d\le G_c(B)`$，则

```math
 \liminf\left(
 \frac{(p-1)\log B}{2304e^\gamma B}-\log\log B
 \right)\ge -1 .
 \qquad (1)
```

这里 $`\gamma`$ 是欧拉常数。必要条件限制的是整个导子的最小奇素因子。它允许 $`p`$ 增长。没有假设这样的零点序列存在，也没有无条件地排除它。

实际可用的假设比上面的更宽。令

```math
 g=G_c(B),\qquad y=e^g,\qquad s=t/g .
```

只要对同一个固定 $`c>1`$ 有

```math
 \log d\le e^B/B^2,\qquad
 \sum_{\ell\mid d,\ \ell>y}\frac{\ell^s-1}{\ell}=o(k/t),
 \qquad (2)
```

就有 (1)。全文 $`\ell`$ 跑素数。若 $`\log d\le y`$，因 $`g=o(B)`$，第一个条件自动成立。大于 $`y`$ 的导子素因子至多 $`y/g`$ 个，每项至多 $`y^{s-1}=k/y`$，故第二个条件也成立。

## 2. 和数与模数

只需处理 $`p\le10^4 B t/k`$，其余情形 (1) 的括号趋于正无穷。取

```math
 D=\mathrm{lcm}\left(d,\prod_{\ell\le y}\ell\right),\qquad
 n=(D/p)2^j,\qquad H=\log n=e^B/B+O(1).
```

由切比雪夫估计，$`y\ll\log D\ll e^B/B^2`$，故可以选到这样的非负整数 $`j`$。$`p< y`$，且在 $`D`$ 中仅一次。令 $`\lambda=(1-\beta)H=1/B+O(e^{-B})`$。有 $`\log H=B-k+o(1)`$。

先说明 $`d`$ 超过 $`H`$ 的任意固定幂。在模 $`d`$ 下对 $`P=(n/2)^{1/100}`$ 至 $`2P`$ 用 [Tao 讲义定理 2(ii)](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/)。$`(1-\beta)\log d\le B^{-2}`$，$`\log P/\log d\gg B`$，两项相对误差均为 $`o(1)`$。如 042 第 2 节，乘特征求和，得到该区间上 $`\sum\xi(\ell)\log\ell`$ 的模长 $`\gg P`$。由 [036 第 2 节](036-arc-list.md) 的 Siegel–Walfisz 论证即得结论。这一步只需相对误差趋零。

令 $`\mathcal A`$ 为区间 $`[n,2n]`$ 中模 $`D`$ 与 $`n`$ 同余的整数，全部是偶数。令 $`N=\sum_{m\in\mathcal A}m`$，写 $`J(m)`$ 为原题实部。下文证明

```math
 \frac1N\sum_{m\in\mathcal A}J(m)
 =-\frac{e^{-2\lambda}}{p-1}\frac D{\varphi(D)}
 +o(1/t).
 \qquad (3)
```

这也解释了选择 $`D`$ 的理由。$`D`$ 和 $`n`$ 共享除 $`p`$ 外的全部素因子，而对 $`v=n\pm2^i`$，能同时整除 $`D,v`$ 的素数只有 2 和可能的 $`p`$。

若冻结命题成立，则 (3) 左边至少为 $`-1/1152`$。由 [Mertens 乘积公式，定理 6.3.1](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，$`D/\varphi(D)\ge e^\gamma g+O(1)`$，故

```math
 p-1\ge 1152 e^\gamma g\,(1-o(1/t)).
```

这给出 (1) 右端换成 $`-c`$ 的结论。对任意固定 $`1< c'< c`$，把 $`c`$ 换成 $`c'`$ 会使 $`y`$ 增大、$`s`$ 减小，(2) 仍成立。令 $`c'`$ 降至 1，即得 (1)。

## 3. 原题在这组余类上的平均

沿用 [041](041-progression-mean.md) 的 $`\mathfrak S_D(v)`$、$`\theta_d(v)`$。取 $`a=0`$ 或 $`a=\pm2^i`$，$`1\le i\le L_{2n}`$，令 $`v=n+a`$。设 $`R`$ 为全部有序素数对的对数权计数。由 041 式 (7) 的证明，

```math
 \frac1N\sum_{m\in\mathcal A}R(m+a)
 =\mathfrak S_D(v)\left(1+e^{-2\lambda}\theta_d(v)\right)
 +O(BH^{-1/2}).
 \qquad (4)
```

核对精度如下。特征诱导到模 $`D`$ 保留零点，且 $`(1-\beta)\log D\ll B^{-2}`$。在 $`(n/2)^{1/100}\le x\le3n`$ 下，定量 Linnik 定理的第一项相对误差为 $`O(\exp(-c_1 B\log B))`$，$`c_1>0`$。第二项 $`O((\log D)^2/D)`$ 更小。于是 041 式 (6) 的前缀误差仍可取 $`O(nH^{-1/2}/\varphi(D))`$。由 $`\log D\ll H`$，有 $`D/\varphi(D)\ll B`$，可将乘积在 $`H`$ 分开，对更大素数用 $`\sum_{\ell\mid D,\ell>H}1/\ell\ll1/\log H`$。据此对允许的余类求和。一阶特征平均为 $`O(d^{-1/2})`$，非单位端点、平移边界与整数取整误差均可吸收。

设 $`M_m(m+a)`$ 用和数 $`m`$ 自己的素数范围与主弧，对频率 $`m+a`$ 取实部。定义

```math
 Q=\lfloor\log_2(n+2)\rfloor^2,\qquad
 C_v=\sum_{q\mid D,\ q\le Q}
 \frac{\mu(q)^2c_q(v)}{\varphi(q)^2}T(Q/q).
```

由 [001 第 2 节](001-multiples-of-six.md) 和 041 式 (10) 的证明，

```math
 \frac1N\sum_{m\in\mathcal A}M_m(m+a)=C_v+O(B/H).
 \qquad (5)
```

001 中的素数和近似误差在积分并除以 $`m`$ 后至多为 $`O(H^{-8})`$，相位变化为 $`O(Q^3/\sqrt n)`$。此处平移至多 $`\sqrt{2n}`$，只改变常数。把 $`Q_m`$ 改成 $`Q`$ 的代价为 $`O(B/H)`$，在不整除 $`D`$ 的分母上按周期求和的误差为 $`O(DQ^3/n)`$。整除时分子相位恰给 $`c_q(v)`$。

展开 [001 第 1 节](001-multiples-of-six.md) 的恒等式，截断权误差除以 $`m`$ 后为 $`O(1/H)`$。补齐全圆素数范围的误差为 $`O(H^2/\sqrt n)`$。把 $`L_m`$ 换成 $`L_n`$ 在平均上只花费 $`O(B/H)`$。实际上 $`L_{2n}-L_n\le1`$，(4) 给出每个非负计数的平均上界 $`O(B)`$，001 的主弧公式逐项取绝对值后由 [033 第 5 节](033-rational-twist.md) 也得 $`O(B)`$。所以 (3) 左边等于 (4) 与 (5) 主项之差在中心的值，减去它在移位上的平均，再加 $`O(BH^{-1/2})`$。

## 4. 一次处理边界和尾项

设 $`A_v`$ 为同时整除 $`D,v`$ 的素数集。记 $`W_v=\prod_{\ell\in A_v}(1-1/\ell)^{-1}`$，令 $`V_v`$ 为在 $`A_v`$ 中独立以概率 $`1/\ell`$ 选入各素数所得的乘积。由 [004 第 2 节](004-truncation.md) 和 [008 第 1 节](008-divisors.md)，

```math
 |C_v-\mathfrak S_D(v)|
 \ll W_v\,\mathbb E\min(1,\sqrt{V_v/Q}).
 \qquad (6)
```

这里的乘积只用 $`D`$ 的素因子。为看清一致性，将分母拆成 $`q=rb`$，$`r\mid(D,v)`$，$`b\mid D`$，$`(b,v)=1`$，只取平方自由分母。$`r`$ 的权重为 $`\mu(r)^2/\varphi(r)`$。若 $`r\le Q`$，将 $`b`$ 的和补全并去掉积分截断的误差为 $`O(\sqrt{r/Q})`$，只用绝对收敛的 $`\sum_b\mu(b)^2\sqrt b/\varphi(b)^2`$。若 $`r>Q`$，按补全后乘积至多 1 估计。相加即为 (6)。

对非零移位，$`A_v\subseteq\{2,p\}`$，故 $`W_v\le3`$，$`V_v\le2p`$，(6) 为 $`O(\sqrt p/H)`$。又由 $`(d,v)\le8p`$ 及 041 式 (5) 后的估计，$`|\theta_d(v)|\ll\sqrt{p/d}`$。所以移位项各自为 $`o(1/t)`$。

中心有 $`W_n\le D/\varphi(D)\ll B`$。对 $`0< s\le1/2`$，用 $`\min(1,\sqrt z)\le z^s`$，再分解独立乘积，可得

```math
 W_n\,\mathbb E\min(1,\sqrt{V_n/Q})
 \le W_n\exp\left(
 \sum_{\ell\in A_n}\frac{\ell^s-1}{\ell}-s\log Q
 \right).
 \qquad (7)
```

取第 1 节的 $`s=t/g`$。大于 $`y`$ 的部分由 (2) 控制。小素数部分补入 $`p`$，再对 Mertens 公式 $`\sum_{\ell\le x}(\log\ell)/\ell=\log x+O(1)`$ 分部求和，得到

```math
 \sum_{\ell\le y}\frac{\ell^s-1}{\ell}
 =\int_0^t\frac{e^u-1}{u}\,du+O(k/g)
 =(1+o(1))\frac{k}{t}.
 \qquad (8)
```

确实，在对数坐标 $`w`$ 上，权 $`(e^{sw}-1)/w`$ 从 $`s`$ 单调增至 $`(k-1)/g`$，所以分部误差如上。积分与 $`e^t/t`$ 的比趋于 1，由洛必达法则可见。

因为 $`\log Q=2B-2k+O(1)`$，

```math
 s\log Q=k+\left(c+o(1)\right)\frac{k}{t}.
```

将其与 (8) 代入 (7)，用 $`\log W_n\le k+O(1)`$，得上界

```math
 \exp\left(-(c-1+o(1))\,\frac{k}{t}\right)=o(1/t).
 \qquad (9)
```

这里 $`c>1`$ 至关重要。最后 $`\theta_d(n)=-1/(p-2)`$，$`\mathfrak S_D(n)=(D/\varphi(D))(p-2)/(p-1)`$。于是中心保留下来的正是 (3) 右边，证明完毕。

## 5. 核验范围和待证问题

[DivisorMoment.lean](../lean/DivisorMoment.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/DivisorMoment.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.DivisorMoment.cut | 在对数坐标统一控制截尾和边界 |
| BOC.DivisorMoment.factor | 从除数权到选入概率的局部等式 |
| BOC.DivisorMoment.bound | (7) 的有限子集形式，取各坐标为素数的对数，截点为 $`\log Q`$ |

从积分到 (6) 的归约、极限和零点的必要条件为纸面推导。下一步反过来问，若要让主弧的损失很小，中心的奇异级数至多能有多大。特别需要检查 (9) 中出现的 1 是否也是这个反向问题的临界常数。冻结命题未证。
