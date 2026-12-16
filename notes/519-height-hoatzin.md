# 519 · 每次跳变可以单独选区间和符号

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightHoatzin.lean)

在 [518](518-height-coucal.md) 的每个指定和数 $`v`$，令 $`D_v(y)=P(v-y)-S_y(v)`$，保留 $`H=\log n,h=1+\log H,T=n/H^8,I=[T,v-T)`$。令

```math
 R=\sqrt n\exp(-u),\quad Q_0=\sqrt n/H^B,\qquad
 B\log H\le u\le H^\alpha,\quad 0< \alpha<1 .
```

$`B`$ 是充分大的固定常数。将 518 式 (1) 的权写成 $`W_Q=A_Q+B_Q`$，第一项为积大于 $`Q`$ 的不同小素数对的对数和，第二项为 $`(k-1)_+L`$。对每个整数 $`m\in(R,Q_0]`$ 写 $`\delta_m W=W_m-W_{m-1}`$。任给固定 $`A>0`$，可取 $`B=B(A)`$ 使

```math
 \boxed{\sum_{R< m\le Q_0}\sup_{J\subset I}
 \left|\sum_{y\in J}D_v(y)\left(\delta_m W(y)+
 [m=P^-(y)]\log y\right)\right|\ll_A nH^{-A}.} \qquad(1)
```

$`J`$ 取区间，$`P^-`$ 为最小素因子。因而

```math
 \boxed{\sum_{R< m\le Q_0}\sup_{J\subset I}
 \left|\sum_{y\in J}D_v(y)\delta_m W(y)\right|
 \ll nh(1+u)/H .} \qquad(2)
```

特别是 $`\alpha<3/4`$ 时，(2) 为 [484](484-height-lorikeet.md) 步长的 $`o(s)`$。两表每个和数都可以给每次跳变单独选区间，乘任意绝对值不超过一的系数，再取中心减移位平均。单靠两个端点的读数接近，不能保证这种总变差界。

## 1. 同一个右端的变化

在 $`m=p`$ 为素数且 $`p\mid y`$ 时，记 $`k`$ 为小于 $`p`$ 的不同素因子数，$`b`$ 为它们的对数和，$`d`$ 为这些素因子的额外重数所给的对数和。置 $`a=\log p,c=\nu_p(y)a`$，以 $`L`$ 表示严格大于 $`p`$ 的素因子带重数的对数和。因此 $`Y=\log y=b+d+c+L`$。没有旧对的乘积等于素数。此时

```math
 \delta_p A=ka+b,\qquad
 \delta_p B=kL-(k-1)_+(L+c).
```

若 $`k\ge1`$，两式相加得到 $`Y-d-k(c-a)`$。若 $`k=0`$，两式均为零。于是统一为

```math
 \delta_p W=[p\mid y]\log y-[p=P^-(y)]\log y
 -\sum_{\substack{q< p,\ j\ge2\\pq^j\mid y}}\log q
 -\sum_{\substack{q< p,\ j\ge2\\p^jq\mid y}}\log p. \qquad (3)
```

$`q`$ 只取素数。这里新素因子与旧素因子的相交在同一个 $`y`$ 处完成，先按整数重数去对角，再取对数权。如把两次命中先各自对 $`y`$ 求和，式 (3) 中的整除条件就会丢失。

若 $`m=pr`$ 为两个不同素数的积，两个因子早已进入，此时只有

```math
 \delta_m W=-[m\mid y]\log m. \qquad (4)
```

其他合数没有变化，尤其不能在 $`p^2`$ 处再扣一对。任意两个截点间逐项求和，既包含先进入后离开的新对，也包含原来就在表里的旧对。

## 2. 每个跳点分别求和

按 [518 式 (5)](518-height-coucal.md) 的证明，令 $`E(l)=\sup_{J\subset I}|\sum_{y\in J,l\mid y}D_v(y)|`$。对任意固定 $`C`$，取足够大的 $`B`$，有

```math
 \sum_{l\le H^C Q_0}E(l)\ll_A nH^{-A-2}.
```

这里先定 $`A`$，再选 $`C>3(A+6)`$，最后选 $`B`$。短模数总和由 [Bombieri–Vinogradov 定理](https://www.numdam.org/item/10.5802/pmb.24.pdf#page=2) 和 [514 第 4 节](514-height-cotinga.md) 的局部均值给出。(3) 的第一项用分部求和，(4) 直接估。两项只多花 $`O(H)`$。

(3) 末两项可合在一起按 $`t^j r`$ 计，$`t,r`$ 为相异素数，跳点就是 $`\max(t,r)`$。若 $`t^j\le H^C`$，则 $`t^jr\le H^CQ_0`$，而且模数唯一确定高次幂、另一个素数及跳点，故适用上式。若 $`t^j>H^C`$，用 $`|D_v|\ll H`$，全部绝对贡献至多

```math
 \ll nH^2\sum_{t^j>H^C,\ j\ge2}t^{-j}\sum_{r\le Q_0}r^{-1}
 \ll nH^2 h H^{-C/3}.
```

最后一步用 $`\sum_{t,j\ge2}t^{-2j/3}<\infty`$。这就证明 (1)。

## 3. 首次进入的项和可用的权

若 $`R<P^-(y)\le Q_0`$，因 $`R^3>n`$ 及 $`y\ge T>Q_0`$，必有 $`y=pq`$，$`R<p\le q\le n/R`$，允许相同。对每个 $`p`$，按 [518 第 4 节](518-height-coucal.md) 筛 $`q,v-pq`$，真实权与参照权各自乘 $`\log y`$ 后的和皆 $`\ll nh/p`$。确实 $`n/R<T`$，$`q>n^{1/3}`$，长度上界 $`n/p>n^{1/2}`$，原两个筛参数都适用。按倍增区间与素数定理，$`\sum_{R<p\le Q_0}1/p\ll(1+u)/H`$。由此得 (2)。

设 $`Z_Q=\sum_{y\in I}D_v(y)W_Q(y)`$。对任意有限多截点 $`R\le Q_1<\cdots<Q_l\le Q_0`$（此处 $`Q_0`$ 仅作上界），若 $`\sum_i c_i=0`$ 且所有前缀和的绝对值至多一，则

```math
 \left|\sum_i c_i Z_{Q_i}\right|\ll nh(1+u)/H .
```

因为逐跳展开后系数就是前缀和的相反数。即使按中心选很多次交替正负号，也只能得到这个量级的上界。若权和是一、前缀和有界，读数保留原来的常数项到同样精度。故 $`\alpha<3/4`$ 时，仍须确定至少一处的绝对水平，尤其是 [518 式 (3)](518-height-coucal.md) 的方向。

这里先合并了 $`A`$ 和 $`B`$。下一步检验若把两枚同时越界的素数看作稀有项，分别对两种权估计，是否已经会超过步长预算。

Lean 核验单点代数、旧对、有限加权与分部求和。素数分布、截尾、总变差界及跨表结论为纸面推导。