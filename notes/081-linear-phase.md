# 081 · 奇特征内部的高度差

2026-12-14 · [题面](../README.md) · [Lean](../lean/LinearPhase.lean)

[077](077-parity-laplace.md) 的每个模平方都允许独立旋转。这使我们能把 [080](080-short-relation.md) 的同时逼近限制在各奇特征内部，且只需线性目标。

## 1. 判据

沿用 [078](078-phase-erase.md) 的表和参数，只计导子整除 $`D`$ 的非主特征。写 $`\rho=\beta+it`$，$`b_\rho=n^{\beta-1}`$，令

```math
 a=\int_0^\infty e^{-u}\log u\,du,\quad
 G(t)=e^{-iat}\Gamma(1+it),\quad
 R_\chi=\sum_{\rho\in\chi}b_\rho |G(t)|.
```

每个有零点的奇特征任选非空子表和其中一个高度 $`t_\chi`$。收集所选项中所有不同的正数 $`|t-t_\chi|`$ 组成向量 $`\lambda`$，维数为 $`d`$。记

```math
 U=\sum_{\chi\ \mathrm{odd}}\left(
 \sum_{\mathrm{selected}} b_\rho\min\{|t|^6,|G(t)|\}
 +\sum_{\mathrm{omitted}} b_\rho |G(t)|\right).
```

若窗口涉及的偶数均满足冻结下界，则至少有一项成立。

- 奇偶能量满足

```math
 S\left(\sum_{\chi\ \mathrm{odd}}R_\chi^2-
 \sum_{\chi\ \mathrm{even}}R_\chi^2\right)
 \le C+S-M+O(k/h+SU).
 \qquad (1)
```

- 存在整数向量 $`m`$ 使

```math
 \|m\|_\infty\ll hdk,\qquad
 \frac{\pi}{2(H+a)}<|m\cdot\lambda|\ll dk/L.
 \qquad (2)
```

若 $`d=0`$ 只可能有第一项。若全部奇块高度为 $`O(h^{-1/3})`$，全选给出 $`SU\ll1/h`$。

## 2. 平均与对齐

对 $`|v|\le L/2`$，将 078 的 $`A(v+\log u)`$ 按密度 $`u e^{-u}`$ 平均。它在 $`|\log u|\le6k`$ 时至少为 $`-O(k/h)`$，全轴绝对值为 $`O(h)`$，故平均仍至少为 $`-O(k/h)`$。

只在 Beta 因子里把两个实部换为 1。由中值定理单项误差至多为

```math
 \frac{14k}{H}\int_0^1 [x(1-x)]^{-1/10}
 |\log(x(1-x))|\,dx.
```

由 [066](066-conductor-gap.md) 的有界单端权和，总误差为 $`O(Sk/H)`$。剩下的平均按 077 的 Euler 积分恰为

```math
 C+S-M+S\sum_\chi\chi(-1)|Z_\chi|^2,\qquad
 Z_\chi=\sum_{\rho\in\chi} b_\rho G(t)e^{i(H+a+v)t}.
```

偶块用 $`|Z_\chi|\le R_\chi`$。对差向量应用 080 第 2 节，半径换为 $`L/2`$，目标为 $`-(H+a)\lambda`$，精度改为 $`1/h`$。取 $`N=\lceil4\pi h\rceil`$，常数项下界仍成立。失败时负余弦给出 (2)。成功时各奇块除去公共相位 $`e^{i(H+a+v)t_\chi}`$，所选项剩余角 $`z`$ 模 $`2\pi`$ 满足 $`|z|\le1/h`$。空差向量时取 $`v=0`$。

按密度 $`e^{-u}`$ 令 $`Y=\log u-a`$，则 $`G`$ 是其特征函数。由中心化和有限三阶绝对矩，

```math
 \Re G(t)\ge1-t^2\mathbb E(Y^2)/2,\qquad
 |\Im G(t)|\le |t|^3\mathbb E|Y|^3/6.
```

小高度时实部至少为一半，有理化给出 $`|G|-\Re G\le|\Im G|^2`$。用 $`1-\cos z\le z^2/2`$ 和 $`2|z\Im G|\le z^2+|\Im G|^2`$，结合平凡界 $`2|G|`$ 与 $`|G|\le1`$，全域有

```math
 |G(t)|-\Re(e^{iz}G(t))
 \ll \min\{|t|^6,|G(t)|\}+h^{-2}.
```

未选项至多损失两倍模长。因此各奇块的 $`R_\chi-|Z_\chi|`$ 之和为 $`O(U+h^{-2})`$。平方差再乘至多 $`2R_\chi\ll1`$，代入即得 (1)。

## 3. 核验范围

Lean 4.36.0 严格检查通过，仅标准三公理。

| 定理 | 内容 |
| --- | --- |
| BOC.LinearPhase.sixth | 实部至少一半时，模与实部之差由虚部上界的平方控制 |
| BOC.LinearPhase.loss | 单边误差转为平方差上界 |
| BOC.LinearPhase.exclude | 负余弦排除零附近的整个区间 |

平均、相位选择和判据为纸面推导。尚未证明真实表违反 (1)，也没有排除 (2)。
