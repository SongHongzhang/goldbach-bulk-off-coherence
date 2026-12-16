# 393 · 用素因子个数降阶，从范数恢复一个整数

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightQuill.lean)

[392](392-height-spire.md) 限制了沿原扰动盒逐个素数延伸的办法。回到 [386](386-height-shell.md) 的余因子，给每个小素数同一个单位根。只需要次数 $`O(\log h)`$ 的一个圆分域，且有精确的最近整数判据。这里 $`h=1+\log\log n,\ t=\log h`$。

## 1. 素因子个数的指数矩

沿用 [376](376-height-rotor.md) 和 386 的 $`a(x),C_d(w),C,\Delta,f`$，特别是 $`f=C+\Delta C_1`$。写 $`\Omega(d)`$ 为含重数的素因子个数，$`\Omega(1)=0`$。取 $`\rho=4/3`$。对所有中心及移位，

```math
 \sum_{d\le n^{1/4}} C_d(w)d^{-1/t}\rho^{\Omega(d)}
 \ll W(w)t^5,\qquad W(w)=w/\varphi(w)\ll h . \qquad (1)
```

由 [377 式 (2)](377-height-trace.md) 和 386 第 1 节，保留 $`W(w)`$，写 $`d=g^2uv`$，再放宽求和。对 $`g`$ 的级数用 $`\rho^2`$，对 $`u,v`$ 各用 $`\rho`$ 和 $`W`$，因为 $`W(uv)\le W(u)W(v)`$。具体地，固定 $`b=\rho,\rho^2`$，有

```math
 \sum_{j\ge1} W(j)b^{\Omega(j)}j^{-1-s}\ll\zeta(1+s)^b,\qquad s>0.
```

各 Euler 因子为 $`1+b p^{-1-s}+O(p^{-2- s})`$，由 $`b<2`$ 一致成立。取 $`s=2/t,1/t,1/t`$，用 $`\rho^2+2\rho<5`$ 得 (1)。对 $`d>n^{1/4}`$ 只在折回指数后使用此权，不能直接套用 (1)。

## 2. 两端相同的扭动

设 $`r`$ 是不小于 $`8t`$ 的最小二幂，$`\zeta`$ 为本原 $`2r`$ 次根。用

```math
 F(x)=a(x)^{-1/t}\zeta^{\Omega(a(x))}
```

同时扭动两端。对 $`d=a(x)a(y)`$，写 $`\Omega(d)=lr+j,\ 0\le j< r`$。用 $`\zeta^r=-1`$，在实系数多项式模 $`X^r+1`$ 中合并，置

```math
 c_j=C\mathbf1_{j=0}+\Delta
 \sum_{\Omega(d)\equiv j\bmod r}(-1)^l C_d(w)d^{-1/t}.
```

这指定了系数的算法，无需从单个复数反解实系数。由 (1) 及 $`C=O(h)`$，

```math
 \sum_{j< r}\rho^j|c_j|\ll ht^5,\qquad
 |c_0-f|\ll \rho^{-r}ht^5+H^2 n^{-1/(4t)}=o(1/t),\qquad H=\log n .
```

事实上污染常数项的小积都有 $`\Omega(d)\ge r`$。大积在第一式至多付 $`\rho^r H^2n^{-1/(4t)}=o(1)`$。这里 $`8\log(4/3)>2`$。

## 3. 不先对称化

取 $`D,R`$ 为分别不小于 $`t,ht^6`$ 的最小二幂，$`T=RD`$。取最近整数 $`b_j`$ 逼近 $`Dc_j`$，则 $`|b_j|\le 2D|c_j|`$。令

```math
 A=T+b_0,\quad Q(X)=\sum_{1\le j< r} b_j X^j,\quad
 N=N_{\mathbb Q(\zeta)/\mathbb Q}(A+Q(\zeta)).
```

有 $`A\sim T`$，$`u=\sum_{j\ge1}\rho^j|b_j|/A\ll1/t`$（仅求和到 $`r-1`$）。所有共轭非零且成复共轭对，故 $`N`$ 是正整数。

用 $`\mathcal T`$ 表示所有嵌入的平均。$`\mathcal T\zeta^a`$ 在 $`r\nmid a`$ 时为零，在 $`r\mid a`$ 时为 $`(-1)^{a/r}`$。故对 $`s\ge1`$，

```math
 \left|\mathcal T(Q(\zeta)/A)^s\right|\le\rho^{-r}u^s.
```

这里平均作用于整个幂。展开后每个留下的次数都是正的 $`r`$ 倍数，乘上 $`\rho`$ 的相应次幂至少增大 $`\rho^r`$ 倍。若先把 $`Q`$ 换成它和复共轭之和，二次就能回到次数零。

因此展开各嵌入的对数再取实部，得

```math
 \left|\frac1r\log N-\log A\right|\le\rho^{-r}\frac{u}{1-u},
 \qquad |N^{1/r}-A|\ll T\rho^{-r}/t=o(1).
```

所以对每个充分大的偶数，$`N^{1/r}`$ 的最近整数正是 $`T+b_0`$。

## 4. 有限处的剩余目标

按 [378](378-height-crown.md) 的标量乘积公式，得到等价检验

```math
 \sum_p v_p(N)\log p\ge r\log(T-1/2)
 \quad\Longleftrightarrow\quad b_0\ge0 . \qquad (2)
```

左侧门槛为 $`O(t^2)`$。若逐大偶数满足 (2)，则 $`f\ge-o(1)`$，与 [376](376-height-rotor.md) 的无界失败列矛盾。尚无独立的整除下界。下一步利用中心与移位的区别，检验能否使中心的所有折回项都非正，同时只在移位平均上支付污染。

Lean 核验了指数预算、正次数下界、加权尾和与乘积展开、从小对数到最近整数及符号步骤。上筛、迹、级数和渐近合并为纸面证明。
