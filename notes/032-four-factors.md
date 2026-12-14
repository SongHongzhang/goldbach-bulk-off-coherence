# 032 · 两个素数和两个长余因子

2026-12-14 · [题面](../README.md) · [前一篇](031-parity-transfer.md) · [Lean](../lean/FourFactors.lean)

[031](031-parity-transfer.md) 要估计带两个刘维尔符号的相关。将指数权对参数求导可以迫使除数大于 1，却不能保证它有固定正幂的长度。这里在反射之前先用 [025](025-two-marks.md) 的两个标记。新的充分条件中，四个乘法变量都介于和数的 $`1/100`$ 次幂与 $`99/100`$ 次幂之间。两个素数上可以只取区间指示函数，符号都放在余因子上。

## 1. 要检验的和

用 031 的 $`n,H,h,\ell,H_m,\mathcal B_n,D_m`$。也就是说，$`H=\log n`$，$`h=\log H`$，$`\ell=\log h`$，$`H_m=\log m`$，$`D_m=R(m)/m-\mathfrak S(m)`$。算子 $`\mathcal B_n`$ 取中心值减去二次幂移位值按 $`m/n`$ 加权的平均，也允许仅取中心值。设

```math
\alpha=1/100,\qquad v_d=\frac{\log d}{H_m},\qquad
B_{s,m}(u)=\lambda(u)\prod_{p\mid u,\ p\ {\rm prime}}(1-e^{-s v_p}).
```

对 $`a,b\in[\alpha,1-\alpha]`$ 和 $`s>0`$，定义

```math
Q_m(s;a,b)=\frac{H_m^2}{m}
\sum_{\substack{pu+qv=m\\\alpha < v_p\le a,\ \alpha < v_q\le b\\u,v\ge m^\alpha}}
B_{s,m}(u)B_{s,m}(v).
```

其中 $`p,q`$ 为素数，$`u,v`$ 为正整数。对有多个选择的数，按所有选择计数。**没有互素、平方自由或最小素因子限制。** 移位时参数 $`s,a,b`$ 固定，除数尺度随 $`m`$ 改变。

取 $`r=8192\ell`$，$`U=1024r=2^{23}\ell`$，$`N=\lceil4U\rceil`$，仍用 031 的节点公式

```math
s_j=\frac{U+\ell}2+\frac{U-\ell}2
 \cos\frac{(2j-1)\pi}{2N},\qquad 1\le j\le N .
```

以下为纸面结论，对每个充分大的偶数成立。

```math
\boxed{
\max_{1\le j\le N}\sup_{a+b <1}
 e^{(1-a-b)s_j}|\mathcal B_n Q(s_j;a,b)|\le h^4
\quad\Longrightarrow\quad
|\mathcal B_n D|\ll h^{-1}.}
\qquad (1)
```

因此由 031 式 (2)，原题如有充分大的失败偶数，它必定在一对素数区间和某个节点上违反上述检验。**只要求两个上端指数之和小于 1。** 上端之和越接近 1，所需的指数衰减越弱。检验左边仍未得到所需上界。若能在这些参数上一致地证明 $`|\mathcal B_n Q|\ll H^{-c}`$，其中 $`c>0`$ 为任意固定数，就已足够，因为 $`e^U=H^{o(1)}`$。

## 2. 构造原点值等于目标偏差的整函数

先让 $`pu+qv=m`$，$`p,q>m^\alpha`$ 为素数，$`u,v>1`$，$`(pu,qv)=1`$。这一节和下一节先按这些条件求和。取 $`c\mid u,d\mid v`$，记 $`w=v_{pqcd}`$。用一维测试函数定义

```math
\mathcal L_m(f)=\frac{H_m^2}{m}\sum_{p,q,u,v} v_pv_q
 \sum_{c\mid u,\ d\mid v}\mu(u/c)\mu(v/d) f(w).
```

由互素性，内层的 $`cd`$ 按 $`uv`$ 的除数恰走一遍。令

```math
k_0=497/500,\qquad k_1=199/200,\qquad \delta=2^{-25}.
```

因为 $`37/38+2\alpha < k_0`$，025 式 (1) 给出对 $`k_0\le k\le 1-\delta`$ 一致的

```math
\mathcal L_m(\mathbf1_{w\le k})=D_m+O_A(H^{-A}).
\qquad (2)
```

这里 $`A`$ 任意固定，参数区间两端都严格留有余量。取光滑非增函数 $`\chi`$，在 $`w\le k_0`$ 为 1，在 $`w\ge k_1`$ 为零。设

```math
F_m(z)=\mathcal L_m(\chi(w)e^{-zw}).
```

对 $`-\chi'`$ 积分，得到 $`F_m(0)=D_m+O_A(H^{-A})`$。这次直接取函数值，不需要从整函数中减去低阶项。

## 3. 控制复参数和去掉截点

对实 $`\xi`$ 有

```math
|\mathcal L_m(e^{i\xi w})|\ll h(1+|\xi|)^4 .
\qquad (3)
```

事实上写 $`c=u/c'`$，则一端的除数和是

```math
e^{i\xi v_u}\prod_{l\mid u,\ l\ {\rm prime}}(1-e^{-i\xi v_l}).
```

令 $`x=pu`$。取绝对值后，可由 $`x`$ 的不同素因子的乘积权控制。对 $`l\le m^\alpha`$ 取 $`\min(2,|\xi|v_l)`$，对更大的素数取 2。即使 $`p\mid u`$ 也成立，因为小素因子全部来自 $`u`$。每侧大素数的选择数至多 $`1/\alpha`$。应用 [030 式 (3)](030-exponential.md)，改变 $`l>m^\alpha`$ 的权只使上筛指数增加 $`O_\alpha(1)`$。这证明了 (3)。

由一维傅里叶反演，支撑在固定紧区间内的光滑测试函数的代价至多是 $`O(h)`$ 乘零至六阶导数的最大值。因 $`w>2\alpha`$，可在 $`[\alpha,2\alpha]`$ 内接上固定的左截断，使测试函数在 $`w\le\alpha`$ 为零。故

```math
|F_m(z)|\ll h(1+|z|)^6 e^{k_1\max(0,-\Re z)}.
\qquad (4)
```

下面只考虑 $`0\le s\le U`$。另取光滑非增函数 $`\psi`$，在 $`w\le1-2\delta`$ 为 1，在 $`w\ge1-\delta`$ 为零。对 $`(\psi-\chi)e^{-sw}`$ 使用 (2) 分部积分。此函数的两个端点值都为零，常数 $`D_m`$ 恰好消失，代价至多 $`O_A((1+s)H^{-A})`$。对 $`(1-\psi)e^{-sw}`$，只需用 (3) 的反演界，因为支撑在 $`w\ge1-2\delta`$，且实际 $`w\le2`$。于是

```math
F_m(s)=\mathcal L_m(e^{-sw})+
 O\left(h(1+s)^6 e^{-(1-2\delta)s}+H^{-1}\right).
\qquad (5)
```

这里 $`2\delta U=\ell/2`$。乘上 $`e^s`$ 后误差仍为 $`O(h^{3/2}(1+U)^6)`$。

## 4. 还原整数上的两个余因子

对正整数 $`u`$ 写

```math
W_s(u)=\sum_{c\mid u}\mu(u/c)e^{-s v_c}.
```

平方自由时，$`W_s(u)=B_{s,m}(u)`$。一般情形写 $`b_u=\prod_{l\mid u,\ l\ {\rm prime}}l`$，直接相乘得

```math
W_s(u)=(-1)^{\omega(u)} e^{-s(v_u-v_{b_u})}
 \prod_{l\mid u,\ l\ {\rm prime}}(1-e^{-s v_l}).
```

所以两者都可以用同一个非负权控制。定义

```math
P_m(s)=\frac{H_m^2}m
 \sum_{\substack{pu+qv=m\\ p,q>m^\alpha,\ u,v\ge m^\alpha}}
 v_p v_q e^{-s(v_p+v_q)} B_{s,m}(u)B_{s,m}(v).
```

要证

```math
\mathcal L_m(e^{-sw})=P_m(s)+
 O\left(h(1+s)^2e^{-(1-\delta)s}+H^{-1/3}\right).
\qquad (6)
```

**平方因子和互素。** 未截断时左侧精确分成两个 $`W_s`$ 和两个素数权。按 $`x=pu,y=qv`$ 归并。和第 3 节类似，对小素数用 $`\min(1,sv_l)`$，大素数用 1。用 [031 第 2 节](031-parity-transfer.md) 中去掉互素要求的上筛，得到即使去掉 $`v_pv_q e^{-s(v_p+v_q)}`$，总绝对质量仍至多为 $`O_\alpha(h(1+s)^2)`$。若 $`x`$ 或 $`y`$ 有不超过 $`H_m^8`$ 的素因子，它必然在相应余因子中，按该节的平方根估计总代价为 $`H^{-1/2+o(1)}`$。更大素数的平方整除一端或同时整除两端，仍按该节点数界处理。至多 $`1/\alpha^2`$ 的重数只增加固定常数。因此可去掉互素限制并把两端的 $`W_s`$ 换成 $`B_{s,m}`$。

**余因子的下限。** 有 $`x`$ 或 $`y`$ 小于 $`m^{1-\delta}`$ 时，按点数和重数直接删去。其余点若 $`u< m^\alpha`$，必有 $`p>m^{1-\delta-\alpha}`$，而 $`q>m^\alpha`$。故 $`v_p+v_q>1-\delta`$。若 $`v< m^\alpha`$ 也一样。保留这个指数因子的节省，对其余部分用上面的绝对质量界，得到 (6)。

## 5. 两列素数上的分部求和

在 $`P_m(s)`$ 中，由两个余因子的下限可知 $`v_p,v_q\le1-\alpha`$。只要 $`s\ge\ell`$ 且 $`n`$ 充分大，$`f(t)=t e^{-st}`$ 在 $`[\alpha,1-\alpha]`$ 上非增。取正测度

```math
d\nu_s(a)=-f'(a)\,da+f(1-\alpha)\,d\delta_{1-\alpha}(a)
```

及相同的第二份测度。对每个 $`m`$ 都有

```math
P_m(s)=\iint Q_m(s;a,b)\,d\nu_s(a)d\nu_s(b).
```

在这里，**两份测度均与和数无关**。因此可以先作中心与移位的差，再取绝对值。

```math
e^s|\mathcal B_n P(s)|\le
 \left(\int e^{sa}\,d\nu_s(a)\right)^2
 \sup_{a,b} e^{(1-a-b)s}|\mathcal B_n Q(s;a,b)|.
\qquad (7)
```

括号内至多为 $`1+s`$，因为连续部分的密度乘 $`e^{sa}`$ 后为 $`sa-1`$，端点贡献为 $`1-\alpha`$。若只用 $`\nu_s`$ 的总质量，所有区间都要按最小的上端 $`\alpha`$ 要求消去。保留 $`a,b`$ 后，当 $`a+b\ge1`$ 时，(7) 中相应的上确界由第 4 节的绝对质量界直接控制在 $`O(h(1+s)^2)`$。

若 (1) 左侧成立，(5)–(7) 给出对 $`F(z)=\mathcal B_n F_m(z)`$ 的全部节点估计 $`e^{s_j}|F(s_j)|\ll h^4(1+U)^2`$。这里 $`H^{-1/3} e^U=o(1)`$，而 $`h^{3/2}(1+U)^6=o(h^4)`$。全平面上 (4) 仍成立。

## 6. 检查圆周平均的余量

对 $`e^z F(z)`$ 用 031 第 3 节的泰勒截断及切比雪夫插值，$`|z|=2U`$ 上的界为 $`O(h(1+U)^6 e^{2U})`$，故 $`N=\lceil4U\rceil`$ 足够。在 $`[0,\ell]`$ 直接用 (4)。取 $`B=C h^4(1+U)^8`$，$`C`$ 充分大，则 $`|F(s)|\le Be^{-s}`$ 在 $`[0,U]`$ 成立。

照 031 第 4 节，在第一象限用 $`2U\Im(z^2/(U^2-z^2))`$，左半圆使用 (4)。因 $`r/U=1/1024`$，得到

```math
\log|F(0)|\le\log B-
 \frac{8192\ell}{\pi}\left(1-\frac{199}{200}
 -\frac{2}{1024(1-1/1024^2)^2}\right).
```

若 $`F(0)=0`$ 就不必估计。右边的减项大于 $`6\ell`$，而 $`\log B=4\ell+O(\log(1+\ell))`$，足以得到 (1)。

## 7. 核验和剩余的估计

[FourFactors.lean](../lean/FourFactors.lean) 使用 Lean 4.36.0 及同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/FourFactors.lean
```

| 定理 | 核验范围 |
| --- | --- |
| BOC.FourFactors.reverseProduct | 平方自由数上互补莫比乌斯卷积的乘积形式 |
| BOC.FourFactors.marks | 任一余因子过小时，两个标记的对数和下界 |
| BOC.FourFactors.rectangle | (7) 所用的非负有限加权和不等式 |
| BOC.FourFactors.cutoff | 两个截点与可用区间的严格比较 |
| BOC.FourFactors.gain | 圆周平均所得的减项严格超过六倍三重对数 |

(1)–(7) 中的解析估计和归约为纸面结果。绝对计数只给出 $`Q_m\ll h(1+s)^2`$，原题仍缺双符号消去。下一步在 $`pu+qv=m`$ 上检验能否先对一组 $`u,v`$ 求平均，在两个素数指标上利用余类分布。
