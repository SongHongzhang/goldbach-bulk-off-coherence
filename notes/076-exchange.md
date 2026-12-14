# 076 · 一次交换给出精确的最优初段

2026-12-14 · [题面](../README.md) · [前一篇](075-prefix-cost.md) · [Lean](../lean/Exchange.lean)

[075](075-prefix-cost.md) 式 (2) 在比较最优初段与任意集合时可以去掉误差。无需配平总权，只要比较从同一集合出发，加入两枚不同素数各能节省多少。保留平方 sinc 积分后也有这个性质。最后再估计不整除中心的素数引起的误差。

## 1. 交换定理

沿用 075 的 $`A_0,B,b,C,x`$，写 $`c=C/b`$。给定非减函数 $`0\le L\le1`$，定义

```math
 U_A^L(x)=\sum_d w_A(d)L(x/d),\quad N_A^L(x)=W_A-U_A^L(x),
 \qquad f_L(A)=\frac{c+N_A^L(x)}{W_A}.
```

允许从固定集合 $`A_0`$ 外的任一有限素数表中任选子集追加。则有一个最优子集恰为该表的初段，允许为空。确实，记

```math
 I_A(p)=U_A^L(x)-U_A^L(x/p).
```

对 $`p\notin A`$，由 $`w_A`$ 的乘法结构，

```math
 f_L(A\cup\{p\})-f_L(A)=\frac{I_A(p)-c}{p W_A}.
 \qquad (1)
```

在最优子集中取素数之和最小者。若它选了 $`p`$，却漏选表内更小的 $`q`$，令 $`A`$ 为移除 $`p`$ 后的集合（含固定部分）。因为移除不能改进，$`I_A(p)\le c`$。由单调性，

```math
 \frac{I_A(q)-c}{q}\le\frac{I_A(p)-c}{p}\le0.
```

于是换成 $`q`$ 仍然最优，和却更小，矛盾。沿初段依次加入时，$`I_A(p)`$ 非减，因为每个旧项的差非减，而新增项的差非负。因此第一个使 $`I_A(p)\ge c`$ 的素数可以不加，之后也不必再试。

取 $`L(u)=\mathbf1_{u\ge1}`$ 即得 075 的硬截点结论。对任何给定有限集合，只需把可选表取至其最大可选素数，因此 075 式 (2) 中有精确的 $`\tau\le f(A)`$。这里可改变初段长度，并不声称按总权匹配选出的那个初段必然更优。

## 2. 保留积分核

现在取 [056](056-progression-spread.md) 的积分，约定截点下方为零，

```math
 L(u)=\mathbf1_{u\ge1}\int_{-u}^u
 \left(\frac{\sin\pi v}{\pi v}\right)^2\,dv,\qquad
 \tau_L=\min_{z\ge B}f_L(A_z).
```

这个函数非减，$`1-L(u)\ll1/u`$ 对 $`u\ge1`$ 成立。对固定 $`\epsilon>0`$，仍可限于 $`z\le y_{1-\epsilon}`$。因为对下一枚 $`p>y_{1-\epsilon}`$，在 [074](074-tail-window.md) 第 2 节的左窗内每个除数对 $`I_A(p)`$ 的贡献至少为原权乘 $`L(1)>0`$，总和趋于无穷。

令 $`P`$ 为不整除原中心的最小素数，写

```math
 \eta=\frac{k}{h}+\frac{1+\log P}{P\sqrt h}.
```

**075 第 1 节的两条推论均可将 $`\tau`$ 换成 $`\tau_L`$，同时将相对误差 $`K/\sqrt h`$ 换成 $`K\eta`$。** 特别是当 $`P\ge\sqrt h`$ 时，误差为 $`O(k/h)`$。

## 3. 非整除素数的影响

记 $`M`$ 为不超过 $`B`$ 且不整除中心的素数之积。对 075 的原中心或选定初段，带符号卷积减去 $`b U_A^L(x)`$ 正好是

```math
 \sum_{\substack{r\mid M\\r>1}}
 \frac{\mu(r)}{\varphi(r)^2}\left(U_A^L(x/r)-U_A^L(x)\right).
 \qquad (2)
```

不能对带符号核直接套用第 1 节。例如 $`M=3`$ 时核为 $`L(u)-L(u/3)/4`$，在 3 处有向下的跳跃。

当 $`r\le h^6`$ 时，由 [063](063-marked-tail.md) 式 (2)、(6) 得

```math
 0\le U_A^L(x)-U_A^L(x/r)
 \ll (1+\log r)(1+N_A(x))/\sqrt h .
```

细节如下。先把硬截点从 $`x`$ 降至 $`x/r`$，沿途用式 (6) 控制 $`1+N_A`$，因为 $`\log r\le6k=o(\sqrt h)`$。再在较低截点将硬截断换成积分核，按 063 第 3 节对单位对数段求和，损失至多 $`O((1+N_A(x/r))/\sqrt h)`$。较高截点的对应损失带有有利符号。

当 $`r>h^6`$ 时用 $`W_A\ll h`$，由 $`\sum_{r\mid M}\sqrt r/\varphi(r)^2\ll1`$ 得总误差 $`O(h^{-2})`$。其余部分利用

```math
 \sum_{\substack{r\mid M\\r>1}}\frac{1+\log r}{\varphi(r)^2}
 \ll\sum_{j\ge P}\frac{1+\log j}{(j-1)^2}
 \ll\frac{1+\log P}{P}.
```

第一步对常数项标记任一素因子，对对数项展开为素因子对数之和，余下乘积有绝对上界。

因此 075 式 (3) 的右侧可以改成

```math
 bW_A(f_L(A)-a)+O\left(\eta(C+bN_A^L(x))\right).
```

这里用到 $`N_A\le N_A^L`$。原中心把题面截点固定到 $`x`$ 的误差按 [069](069-progression-projection.md) 处理，禁选和忽略外部非整除素数的误差沿用 075。第 1 节给出原中心 $`f_L(A)\ge\tau_L`$，反向仍选最优初段并沿余类平均，遂得第 2 节的两条推论。

## 4. 核验范围

[Exchange.lean](../lean/Exchange.lean) 在 Lean 4.36.0 下严格通过，只用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.Exchange.swap | 从保留大素数的符号条件与分子次序推出交换不等式 |
| BOC.Exchange.interval | 非负加权有限和保持逐项次序 |
| BOC.Exchange.optimal | 满足交换条件的任意有限自然数集合代价函数有初段最小解 |

乘法结构与积分估计仍为纸面论证。最优解针对给定活跃配对，尚不能判定实际零点是否越过门槛，也未排除弧外项引起的孤立低值。
