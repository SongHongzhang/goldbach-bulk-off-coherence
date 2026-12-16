# 481 · 移位变换的最坏量级与足够的模数范围

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightWigeon.lean)

令 $`H=\log n,h=1+\log H`$，采用 [478](478-height-smew.md) 的奇除数变换和 [480](480-height-ruff.md) 的 $`M_1,G_q,S_q,f,C`$。这里 $`n=2^a b`$ 是任意充分大的偶数，$`b`$ 奇，$`q`$ 遍历奇平方自由数，$`p`$ 遍历素数。将证明

```math
 \boxed{|(\mathcal D M_1)(n)|\ll n\sqrt h.} \qquad (1)
```

由 480 的两列例子，正负两个方向都达到这个量级。证明还把 [478 式 (2)](478-height-smew.md) 中移位主弧的模数缩到 $`\exp(h^\epsilon)`$，任意固定 $`0<\epsilon<1`$ 都可用。

## 1. 二的乘法阶与实际主弧

令 $`r_q`$ 为二模 $`q`$ 的阶，$`r_1=1`$。对任意固定 $`A>0`$，

```math
 \sum_q f(q)(\log(2q))^A/r_q<\infty. \qquad (2)
```

若 $`r_q\le R`$，则 $`q`$ 整除 $`D_R=\prod_{j\le R}(2^j-1)`$。取 $`R\ge3,\alpha=1/\log(2R)`$，则

```math
 \sum_{r_q\le R}f(q)q^\alpha
 \le\prod_{p\mid D_R}(1+p^\alpha/(p-2))\ll(\log(2R))^{O(1)}.
```

小于等于 $`R^4`$ 的部分用 $`p^\alpha\le e^4`$ 及 Mertens 估计。余下至多 $`O(R^2)`$ 个素数，每个增量 $`O(R^{-4})`$。用 $`(\log(2q))^A\ll_A\alpha^{-A}q^\alpha`$，按阶二进分段得到 (2)。

由 [004 第 1 节](004-truncation.md) 的周期计数及 [001 第 2 节](001-multiples-of-six.md) 的除数展开，

```math
 M_1(n)/n=2C\sum_q f(q)\rho_q(n)+O_A(h^{-A}).
```

具体地，$`Q=Q(n)\asymp H^2`$。周期误差为 $`O((1+\log Q)/L(n))`$，原弧近似按 001 可取 $`O(H^{-3})`$。对 $`q\le\sqrt Q`$ 用 [479 第 2 节](479-height-dunlin.md) 的延长界，代价至多 $`O(Q^{-1/4}\sum f(q)/r_q)`$。其余截断项及完整项用 $`\rho_q\le1/r_q`$ 和 (2)。于是任意固定 $`A>0`$ 均有

```math
 \frac{(\mathcal D M_1)(n)}n=2C\sum_q f(q)S_q(n)+O_A(h^{-A}). \qquad (3)
```

事实上 $`d\mid b,d\le\sqrt n`$ 时把原误差指数多取二，因 $`\sum_{d\mid b}|\mu(d)|/d\ll h`$。大除数仍用 $`O(H^2\tau_0(n)/\sqrt n)`$。

## 2. 每个特征的乘积

若 $`q`$ 与 $`b`$ 共享某个在 $`b`$ 中至少出现两次的素数，则 $`S_q=0`$。否则 [480 式 (2)](480-height-ruff.md) 仍成立，只须把乘积取遍 $`b/q_0`$ 的不同素因子，其中 $`q_0=(q,b)`$。这由平方自由的 $`d`$ 展开直接得到。

对出现的特征 $`\psi`$，令 $`s=1+1/\log H`$。其乘积绝对值满足

```math
 \prod_{p\mid b/q_0}|1-\overline{\psi(p)}/p|
 \ll\left(\frac{\zeta(s)}{|L(s,\psi)|}\right)^{1/2}. \qquad (4)
```

取对数后，$`p>H`$ 的总贡献有界。其余可把逆一次幂换为逆 $`s`$ 次幂，误差由 $`\sum_{p\le H}(\log p)/p\ll\log H`$ 控制。用

```math
 (-\Re\psi(p))_+\le(1-\Re\psi(p))/2
```

并扩至所有素数。两边对数展开中至少二次的项绝对和有界，即得 (4)。

## 3. 非实和实特征分开求和

置 $`l=\log(2q)`$。对非实 $`\psi`$，$`\psi^2`$ 非主。任一非主模 $`q`$ 特征在实轴 $`1\le u\le2`$ 的 $`L`$ 值和一阶导数分别为 $`O(l),O(l^2)`$，只须把级数截到 $`q`$，再用周期部分和至多 $`q`$ 分部求和。对 $`u>1`$，

```math
 \zeta(u)^3|L(u,\psi)|^4 |L(u,\psi^2)|\ge1
```

由对数展开中 $`3+4\cos t+\cos(2t)=2(1+\cos t)^2`$，非单位处也非负。取绝对小常数 $`c_0>0`$，令 $`\delta=c_0 l^{-12}`$。在 $`1+\delta\le u\le2`$ 上，得到下界 $`|L(u,\psi)|\gg c_0^{3/4}l^{-37/4}`$。往一延长时至多损失 $`O(c_0 l^{-10})`$，故取足够小的 $`c_0`$ 后有 $`|L(s,\psi)|\gg l^{-10}`$。

实非主特征只需 $`|L(s,\psi)|\gg1/q`$。取 $`Y=\exp(q)`$，至 $`Y`$ 的对数 Euler 展开实部至少为 $`-\log\log Y-O(1)`$。对 $`x\ge Y`$，由 [Siegel–Walfisz 定理](https://dms.umontreal.ca/~andrew/CurrentEventsArticle.pdf#page=15) 对模数 $`q\le\log x`$ 的各单位类取 $`O(x/\log^5 x)`$ 的对数权误差，主项相消，得

```math
 \left|\sum_{p\le x}\psi(p)\log p\right|\ll x/(\log x)^4.
```

分部求和使 $`Y`$ 以上的一次项有界，高次项绝对可和。所用常数不要求有效。主特征的乘积本来就至多一。

非实特征个数至多 $`\varphi(q)/|G_q|`$，实特征至多 $`2^{\omega(q)}`$。因 $`\zeta(s)\ll h`$，由 (4) 及 480 式 (2) 得

```math
 |S_q(n)|\ll\sqrt h\left(\frac{l^5}{r_q}
 +\frac{2^{\omega(q)}\sqrt q}{\varphi(q)}\right).
```

第一项乘 $`f(q)`$ 后用 (2)。第二项乘后单素数因子为 $`2\sqrt p/((p-1)(p-2))\ll p^{-3/2}`$，甚至可以乘 $`q^{1/4}`$ 求和。这证明了 (1)。

## 4. 用于单侧比较的精度

上节两项可再乘任意固定次的 $`\log(2q)`$ 求和。令 $`Z=\exp(h^\epsilon)`$，则 (3) 中 $`q>Z`$ 的级数尾为 $`O_A(\sqrt h/h^{\epsilon A})`$。用 [479 式 (2)](479-height-dunlin.md) 的精确截断式，令

```math
 B_Q(n)=\sum_{e\mid b,\ e\le Q}g(e)H_Q(e)\frac{\varphi(b/e)}{b/e},
```

其中 $`e`$ 为奇平方自由数。由 $`U(n)/n\gg1/h`$，以下条件足以推出题面

```math
 \boxed{\frac{T(n)}n+2C\sum_{q\le Z}f(q)S_q(n)
 \ge B_Q(n)-\frac{U(n)}{2304n}.} \qquad (5)
```

取 $`\epsilon A>2`$，所有替换代价都是 $`o(U(n)/n)`$，用 [478 第 3 节](478-height-smew.md) 即得。(5) 仍缺实际张量项的有向比较。下一步把移位的乘法特征同实际行一起分组，先检查固定模数下主项和真实配对是否在相同的除数上有相同的相位。

Lean 核验选项界、三角多项式、导数损失、实特征局部代价、平方根、加权截断和合并误差。特征族、解析估计和充分条件为纸面证明。
