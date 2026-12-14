# 035 · 弧上两侧相位的二阶导数

2026-12-14 · [题面](../README.md) · [前一篇](034-arc-sieve.md) · [Lean](../lean/ArcWings.lean)

[034](034-arc-sieve.md) 用分子求和消去了 $`k/(k,m)`$ 较大的弧。若 $`k\mid m`$，分子上的相位完全不动。但离开弧心以后，两个乘积变量仍由同一频率约束。在取绝对值前先对这个频率积分，就能利用相位的曲率。

## 1. 可以同时限制的两个量

用 034 的任意分离系数、$`H=\log m`$、$`Q=m^{1/300}`$，记 $`n_k=k/(k,m)`$。设 $`1\le T,Z\le Q`$。对每个 $`k`$，令 034 中的 $`E_k`$ 为 $`[T,2T]\cap[0,Q]`$ 的任意一个子区间，也允许其反射或空集。则纸面上有

```math
 \boxed{\displaystyle
 \sum_{k\le Q,\ n_k\ge Z}|I_k|\ll\frac{H^9}{\sqrt{ZT}}.}
 \qquad (1)
```

特别地，取 $`X=H^{26}`$，在所有 $`k\le Q`$ 的弧中，可以删掉

```math
 |t|\le Q,\qquad n_k(1+|t|)\ge X
 \qquad (2)
```

的部分，误差 $`O(H^{-3})`$。这里点的实际坐标为 $`c/k+t/m`$。在 $`|t|\le1`$ 上用 034 式 (1) 取 $`Z=X/2`$，其余按正负及二进尺度分段，在每段用 (1) 取 $`Z=\max(1,X/(3T))`$。若所要求的分母超过 $`Q`$ 就没有贡献。总共 $`O(H)`$ 段，且 (2) 在每段截出一个区间。这也允许在每个分母上再截掉一段中心区间。

因此对 [032](032-four-factors.md) 的充分条件，可以只检验**以下两部分之和**，同样保留中心和移位。

1. 分母 $`k\le Q`$、半径 $`Q/m`$ 的全部既约分数弧的补集。
2. 在上述弧内，仅保留 $`X< k\le Q`$ 且 $`n_k(1+|t|)< X`$ 的点。

对 $`k\le X`$，先由 [033](033-rational-twist.md) 一次删去 $`|t|\le X`$，其余点都满足 (2)。对 $`k>X`$ 直接用 (2)。多出的误差乘上 032 的指数因子仍合格。此处仅对四变量和作分割。

## 2. 先积弧上的频率

还用 034 第 4 节的 $`K(t,v)`$，写成 $`K_y(t,v)`$ 以标出乘积尺度 $`0< y\le1`$。另一块尺度记成 $`z`$。对 $`E\subset[T,2T]`$ 为区间及任意实数 $`v,w`$，有

```math
 yz\left|\int_E K_y(t,v)K_z(t,w)e(-t)\,dt\right|
 \ll \frac{\log(2T)}{\sqrt T}.
 \qquad (3)
```

将核中的变量从 $`u`$ 换为 $`x=ye^u`$，

```math
 yK_y(t,v)=\int a_y(x)e(tx)\exp(-iv\log(x/y))\,dx,
 \qquad
 a_y(x)=\frac{y}{2\pi x}\rho(\log(x/y))\theta(m(x-1)).
```

振幅支撑在 $`c_0 y\le x\le C_0 y`$，上界和总变差都是 $`O(1)`$，其中 $`c_0,C_0>0`$ 只依赖固定截断。相同性质适用于第二端变量 $`x'`$。

若 $`v\le\pi c_0 Ty`$，则 $`2\pi t-v/x`$ 单调且至少为 $`\pi T`$。分部积分给 $`yK_y\ll T^{-1}`$，在 $`E`$ 的二次范数至多 $`O(T^{-1/2})`$。另一端由 Plancherel 有 $`\|zK_z\|_2\ll\sqrt z`$，故 (3) 成立。对 $`w\le\pi c_0 Tz`$ 也如此。

否则两个频率均为正。写 $`r=x+x'`$，保留 $`x`$，雅可比绝对值为 1。先积 $`t`$，所得核的模至多

```math
 \left|\int_E e(t(r-1))dt\right|\le\min(T,1/|r-1|),
```

在 $`r=1`$ 只用 $`T`$。固定 $`r`$ 后，内层振幅为 $`a_y(x)a_z(r-x)`$，总变差仍有界。相位略去常数为

```math
 \Phi(x)=-v\log x-w\log(r-x),\qquad
 \Phi''(x)=\frac{v}{x^2}+\frac{w}{(r-x)^2}\gg T .
```

确实 $`x\le C_0 y`$，第一项已至少为常数乘 $`T/y`$。在两个支撑区间的交集内，$`|\Phi'|\le\sqrt T`$ 的区段长 $`O(T^{-1/2})`$，其余至多两段用一次分部积分，同样得到 $`O(T^{-1/2})`$。最后在 $`0\le r\le2C_0`$ 上积分，代价 $`O(\log(2T))`$。这证明了 (3)。负频区间同时反射 $`t,v,w`$ 后取共轭即可，截断取实值。

## 3. 与分母平均同时使用

在 034 的每个二进块，先只保留 $`|v|\le C Q`$，其中 $`C`$ 是该文式 (6) 的常数。记

```math
 B_{a,k}=\frac1{PU}\sum_\chi
 \int_{-CQ}^{CQ}|P_{k,\chi}(v)U_{k,\chi}(v)|\,dv .
```

这个量还依赖所选的块。由 034 式 (5) 和 $`P,U\ge Q^3`$，

```math
 \sum_{k\le Q}\phi_k B_{a,k}^2\ll 1 .
```

取两端各一个块，先对特征反演，再对分子求和。用 034 式 (3)，分子和至多 $`O(H\phi_k/\sqrt Z)`$。这时对两个梅林频率的每一个组合都可以使用本篇 (3)。两侧归一化给出 $`(H/m)^2(PU)(P'U')=H^2 yz`$，刚好提供核外的 $`yz`$。故这对块在 (1) 中的代价至多

```math
 \ll\frac{H^3\log(2T)}{\sqrt{ZT}}
  \sum_{k\le Q}\phi_k B_{a,k}B_{b,k}
 \ll \frac{H^4}{\sqrt{ZT}} .
```

块对总数 $`O(H^4)`$。

对至少一个梅林频率大于 $`CQ`$ 的部分，改用 034 的二次范数。按该文第 4 节，单块高频在式 (2) 左侧平方根中的代价为 $`O(H^2/\sqrt Q)`$，全体块至多 $`O(H^4/\sqrt Q)`$。另一侧用 $`O(H^4)`$，分子和仍有 $`H/\sqrt Z`$ 的因子，故总计 $`O(H^9/\sqrt{ZQ})`$，足以得到 (1)。这个尾界不需要区间假设。

## 4. 剩下的特征配对

对第二类弧，若两个特征为 $`\chi,\psi`$，其乘积必须通过模 $`n_k`$ 的单位群才能有贡献。事实上，任取 $`g\in G_k`$ 满足 $`g\equiv1\bmod n_k`$。把分子 $`c`$ 换成 $`gc`$，加法相位不变，特征乘积多出 $`\chi(g)\psi(g)`$。若此值不为 1，和就为零。单位群向下满射，故给定 $`\chi`$ 后至多有 $`\varphi(n_k)`$ 个可能的 $`\psi`$。特别是当 $`k\mid m`$ 时，只有 $`\psi=\overline\chi`$ 留下。这个结论不限制单个特征的导子。

[ArcWings.lean](../lean/ArcWings.lean) 以 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，限标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ArcWings.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ArcWings.slope | 换元后相位的一阶导数 |
| BOC.ArcWings.curvature | 相位的二阶导数 |
| BOC.ArcWings.lower | 第一项单独给出曲率下界的归一化不等式 |
| BOC.ArcWings.vanish | 群平移不改变权而改变特征乘积时的消失 |

(1)–(3) 的积分估计尚未形式化。下一步在第二类弧分开主特征与非主特征，检验能否将大贡献归结到某个大导子下的素数偏差。第一类弧和冻结命题仍待证明。
