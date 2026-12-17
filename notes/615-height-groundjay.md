# 615 · 每个大素因子只给一份容量，重复占用量控制全部反射

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightGroundjay.lean)

保留 [587](587-height-turaco.md) 的 $`T=X^{0.513}, Z=X^{0.0015}, H=\log X,\ H_0=\log(4X)`$ 和函数 $`P,F,G,G_*`$，只用 $`[1,3X]`$。考虑 [603](603-height-prinia.md) 一类重分。给定 $`0\le Q\le D=P+G_*`$，在 $`y\le T`$ 上不变，置

```math
 \delta=Q-P,\qquad G'=G-\delta,\quad G_*'=G_*-\delta,\qquad
 \varepsilon=\left|\sum_y\delta(y)\right|.
```

在 $`y>T,D(y)>0`$ 处，有唯一素数 $`q>T`$ 整除 $`y`$，且 $`D(y)=\log q`$。用 $`q`$ 作标签，允许 $`y`$ 的质量只沿这一条边送到 $`q`$。每个标签给一份 $`\log q`$ 的容量，未容纳量为

```math
 \Delta=\sum_{q>T}\left(\sum_{u:\,uq\le3X}Q(uq)-\log q\right)_+ .
```

这条边不随反射改变。真实权 $`P`$ 有 $`\Delta=0`$。

## 1. 同时读出所有标签

在 [603](603-height-prinia.md) 至 [607](607-height-galah.md) 的选择中，每个候选点取零或整份 $`\log q`$。此时取所有入选标签的多重集 $`\mathcal L`$，有

```math
 \Delta=\log\frac{\prod_{q\in\mathcal L}q}{\mathrm{lcm}(\mathcal L)} .
```

空积和空集最小公倍数都取一。用 [614 第 2 节](614-height-emuwren.md) 复制正点的图，按编号把候选点放在固定负位，未选和未用位置标一。位置足够，因为 $`\sum D\ll X`$，候选数 $`O(X/H)=o(N)`$。这里素端用素数定理，合数端对 $`R_Z(u)`$ 求和用 [587](587-height-turaco.md) 的 $`B_Z(6X/T)\ll1`$ 及 $`1/u\le2(1/u-T/(6X))`$。可取一张预先配平到两侧大小之比趋一的图，完全不输入中心。则

```math
 \Delta=\sum_{T< q\le3X}(\log q)
 \left(\frac{\exp G_{\rm geom}-\exp P_{q,1}}{1-q^{-2}}-1\right)_+ .
```

分数重分可取每点 $`M`$ 份编号，选其中 $`\lfloor M Q(y)/D(y)\rfloor`$ 份。把图相应放大，在正部内将重数先除以 $`M`$，再令 $`M\to\infty`$，误差至多 $`\sum D/M`$。

## 2. 标签重复与改权量

设 $`A=\sum\delta_+, B=\sum(-\delta)_+`$。正向变化只在合数发生。每个标签下素数点至多占满一份，故 $`\Delta\le A`$。反之，合数点 $`y=uq`$ 一定有 $`u>Z`$，因此只能使用 $`q\le3X/Z`$ 的容量。这些容量合计 $`O(X/Z)`$。于是

```math
 \boxed{\Delta\le A\le\Delta+O(X/Z),\qquad
 \max(A,B)\le\Delta+\varepsilon+O(X/Z).} \qquad (1)
```

对 603、[604](604-height-rhea.md) 的轨道选择，可同时要求 $`\sum JU=\lambda\sum U+o(X)`$，只需再做一个有界权集中检验。[605](605-height-sandgrouse.md) 的块集中同样容许这个测试。607 用其第 2 节零频积分及 604 的 $`U`$ 区间和，按块加总即可。这里 $`J`$ 是选择指示，而 $`b`$ 是各文调和质量，$`\lambda=1/(1+b)`$。所以这些构造可以同时满足

```math
 \Delta=A+o(X)=3\lambda bX+o(X)\gg X.
```

这定位了这些实现违反的真实算术条件。没有证明每个缺配模拟都必须付出同阶代价。

## 3. 传播到所有反射

记 $`C=G*G+2F*G_*`$，$`C'`$ 同样用带撇号的合数端。普通加法卷积满足

```math
 C'-C=-\delta*(2F+G+G'),\qquad Q*Q-P*P=\delta*(P+Q).
```

两个右因子都介于零与 $`2H_0`$ 之间。事实上 $`F+G' \le F+G+P\le H_0`$，后一个和只计不同素因子的对数，素数点单独计。先把正负变化分开，再取二者较大值，得到对所有整数 $`v`$ 同时成立的上界

```math
 \max\{|(C'-C)(v)|,\ |(Q*Q-P*P)(v)|\}
 \le 2H_0\max(A,B).
```

故 $`\Delta+\varepsilon=o(X/H)`$ 时，中心减移位平均也只变 $`o(X)`$。即使要求 [587 式 (3)](587-height-turaco.md) 的完整参照不动，也无需删掉 $`V^2\kappa,D_T,B_Z`$。

**边界。** 这控制了重分的影响，未给真实 $`P`$ 的有向差下界。下一步取 $`\Delta=O(X/H)`$，检验移位平均本身能否一律降到低阶，从而只在中心支付这笔费用。

Lean 核单标签容量、重数、改权代数、上包络和正负差界。标签张量、卷积与渐近估计为纸面证明。
