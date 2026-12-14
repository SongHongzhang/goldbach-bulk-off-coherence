# 079 · 保留近频相位的矩阵检验

2026-12-14 · [题面](../README.md) · [Lean](../lean/BandGram.lean)

沿用 [078](078-phase-erase.md) 式 (1) 和窗口 $`[-L,L]`$。把正负频率都计入，写成

```math
 A(v)=b+\sum_\omega c_\omega e^{i\omega v},
 \qquad b=C+S-M.
```

共轭对称保证右侧实值。若窗口内涉及的偶数均满足原下界，则存在一致的 $`0\le e\ll k/h`$ 使 $`A+e\ge0`$。下文只使用这一必要条件。

## 1. 一个概率分布同时检验多个频率

取窗口内任意对称概率分布 $`\mu`$，记

```math
 K(t)=\int e^{-itv}\,d\mu(v),\qquad
 B(t)=(b+e)K(t)+\sum_\omega c_\omega K(t-\omega).
```

对任意有限实数列 $`\lambda_j`$，矩阵 $`[B(\lambda_j-\lambda_l)]_{j,l}`$ 半正定。事实上相应的二次型是

```math
 \int (A(v)+e)\left|\sum_j z_j e^{-i\lambda_jv}\right|^2d\mu(v).
```

误差已经放入同一积分，选取的频率再多也不用放大 $`e`$。特别地，$`|B(\Omega)|\le B(0)`$。这等价于对所有相位使用非负权 $`1+\cos(\Omega v+\theta)`$。

若只想保留 $`\Omega>0`$ 和常数，取所有非零的 $`t\in\{0,\Omega\}-\left(\{0\}\cup\{\omega\}\right)`$，去重后按绝对值组成集合 $`U`$。若

```math
 \sum_{u\in U}\frac{\pi}{2u}\le L,
```

则把各个独立等概率位移 $`\pm\pi/(2u)`$ 相加。所得 $`K`$ 是余弦乘积，在所需位置都有零因子。因此

```math
 |c_\Omega|\le b+c_0+e.
```

这里可消去任意高次谐波。与 078 保持目标相位相比，左侧少了因子二。若 $`U`$ 的最小元素至少为 $`h^6/H`$，由表长知总位移为 $`O(H/h^4)`$，符合条件。

## 2. 不分离相邻频率

取 $`p=2\lceil k\rceil`$ 个独立的 $`[-L/p,L/p]`$ 均匀变量之和。令 $`\Delta=4p/L`$，则

```math
 K(t)=\left(\frac{\sin(tL/p)}{tL/p}\right)^p,\qquad
 K(0)=1,\qquad
 0\le K(t)\le4^{-p}\quad (|t|\ge\Delta).
```

设 $`G(t)=\sum_{|\omega-t|<\Delta} c_\omega K(t-\omega)`$。由 [066](066-conductor-gap.md) 的单端权和与 Beta 积分绝对界，$`|b|+\sum|c_\omega|\ll h`$。故对任意 $`\Omega\ge\Delta`$，

```math
 \boxed{|G(\Omega)|\le b+G(0)+e+O(h4^{-p}).}
```

尾项为 $`o(1/h)`$。每一带内先按原相位求和，允许重复频率、近零差和频带重叠。这一误差是二阶检验的误差。任意维矩阵应使用第 1 节的完整核。

## 3. 核验范围

Lean 4.36.0 与 [009](009-marks.md) 所列 Mathlib，严格通过，仅标准三公理。

| 定理 | 内容 |
| --- | --- |
| BOC.BandGram.gram | 任意有限非负权的 Gram 二次型实部非负 |
| BOC.BandGram.bound | 非负权下单位模复数和的模不超过总权 |

连续积分、卷积构造及尺度估计为纸面推导。尚未证明真实零点会使矩阵出现负方向，也没有从这些平均恢复原题的逐点下界。
