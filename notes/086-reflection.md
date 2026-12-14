# 086 · 用反射分解夹住原始 Beta 配对

2026-12-14 · [题面](../README.md) · [Lean](../lean/LegendreLoss.lean)

[081](081-linear-phase.md) 对尺度求平均后得到模平方。本篇保留 [078](078-phase-erase.md) 的每一个相位和零点实部。每增加一个勒让德系数，就能单调收紧一侧的界。两界的间距可以用有限和精确算出。

## 1. 先按反射分组

固定一个非主特征，第二端用同块零点的共轭重标。令

```math
 a_\rho=n^{\rho-1}e^{iv\Im\rho},\qquad
 F(x)=\sum_{\rho\in\chi}a_\rho x^{\rho-1},\qquad
 (RF)(x)=F(1-x).
```

在单位区间上用通常的平方积分，内积对第一项线性。因实部大于二分之一，各项平方可积。对应的 Beta 和就是实数

```math
 B_\chi=\langle F,RF\rangle
 =\left\|\frac{F+RF}2\right\|^2-
 \left\|\frac{F-RF}2\right\|^2,\qquad
 A=C+S-M+S\sum_\chi\chi(-1) B_\chi .
```

奇特征和偶特征交换有利与不利的部分。高度为零、实部为一的常函数只出现在对称部分。

## 2. 有限个系数就能控制两侧

取移位勒让德多项式

```math
 P_l(x)=\frac{\sqrt{2l+1}}{l!}
 \frac{d^l}{dx^l}\big[x^l(x-1)^l\big].
```

它在反射下乘以 $`(-1)^l`$。分部积分给出与低次多项式正交，首项系数为 $`\sqrt{2l+1}\binom{2l}l`$。再对自身分部积分，平方范数为 $`(2l+1)\binom{2l}l\int_0^1x^l(1-x)^l\,dx=1`$。令

```math
 r_l(z)=\prod_{j=0}^{l-1}\frac{z-1-j}{z+j},
 \qquad c_l=\langle F,P_l\rangle
 =\sqrt{2l+1}\sum_\rho a_\rho\frac{r_l(\rho)}{\rho+l}.
```

最后一式由分部积分和整数参数的 Beta 积分得到。零端每个边界项均为 $`O(x^{\Re\rho})`$，另一端由多项式零点消失。

对 $`0\le l< m`$ 的 $`|c_l|^2`$ 分奇偶求和，分别记偶项为 $`p_m`$、奇项为 $`q_m`$。令 $`E=\|F\|^2`$。由正交投影，

```math
 2p_m-E\le B_\chi\le E-2q_m .
```

因此偶特征的下界用左端，奇特征的下界用右端取负。每个新系数只改变一端。譬如只算常数项，偶特征已有下界 $`2|\sum a_\rho/\rho|^2-E`$，其中

```math
 E=\sum_{\rho,\sigma}\frac{a_\rho\overline{a_\sigma}}{\rho+\bar\sigma-1}.
```

## 3. 误差仍保留不同零点间的抵消

定义 $`F_m(x)=\sum a_\rho r_m(\rho)x^{\rho-1}`$。两端的间距恰为

```math
 2(E-p_m-q_m)=2\|F_m\|^2 .
```

事实上对 $`z=\rho,w=\bar\sigma`$ 有

```math
 \frac{r_l(z)r_l(w)-r_{l+1}(z)r_{l+1}(w)}{z+w-1}
 =\frac{(2l+1)r_l(z)r_l(w)}{(z+l)(w+l)} .
```

逐对相乘求和即得 $`\|F_l\|^2-\|F_{l+1}\|^2=|c_l|^2`$。因此可以直接用上节的有理式计算剩余量，无需估计无穷级数。对固定表，因

```math
 \left|\frac{z-1-j}{z+j}\right|^2
 =1-\frac{(2j+1)(2\Re z-1)}{|z+j|^2},
```

每个乘积均趋于零。这个收敛没有给出对任意高度的一致小阶数。例如 $`z=1+it`$ 且 $`m\ge1`$ 时，乘积约成 $`|r_m(z)|^2=t^2/(m^2+t^2)`$，高度远大于阶数时几乎没有节省。

## 4. 对真实表的判据

逐块把区间乘以 $`S\chi(-1)`$ 并按大小重排，再相加并加回常数，得到 $`A(v)`$ 的上下界。如果某个内窗点的上界不超过 $`-1/h`$，由 [084](084-shift-projection.md) 可定位一处违反。反过来，若下界始终非负，只能排除这张表的负值路线。尚未在无界尺度找到违反，也未控制逐个偶数的弧外项。

Lean 4.36.0 严格通过 BOC.LegendreLoss.generalStep、BOC.LegendreLoss.step、BOC.LegendreLoss.tail 和 BOC.LegendreLoss.reflect，仅标准三公理。覆盖单项实部一般时的平方差、实部为一时的望远镜求和和两侧界的实数运算。函数投影和交叉项恒等式是纸面结果。
