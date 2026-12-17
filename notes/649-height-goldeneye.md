# 649 · 一般张量幂的有向费用，极限只看局部值在零点的二阶导数

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightGoldeneye.lean)

用 [646](646-height-mallard.md) 的等行列式矩阵 $`M,D`$，阶数 $`N`$。把各素处的 Smith 指数按重数均匀抽取，记两种标准差为 $`\sigma_{M,p},\sigma_{D,p}`$，两列指数在该处的共同取值区间长度为 $`B_p`$（取包含两列的最短区间）。

**纸面定理。** 对任意正整数 $`m`$，

```math
 \boxed{\frac{C(M^{\otimes m},D^{\otimes m})}{N^m\sqrt m}
 =\frac1{\sqrt{2\pi}}\sum_p(\sigma_{D,p}-\sigma_{M,p})_+\log p
 +O\left(m^{-1/6}\sum_p B_p\log p\right).} \qquad (1)
```

常数绝对，不要求标准差有正下界。由 [OpenAI 12 月 14 日稿的矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，距离一的局部值为

```math
 P_{M,p}(\lambda)=\log\sum_i p^{-\lambda s_{p,i}(M)},\qquad
 P_{M,p}''(0+)=\sigma_{M,p}^2(\log p)^2.
```

第二式直接对有限和求导。因此极限是局部二阶导数的平方根先作参照减实际、逐处取正部再加总，最后除以 $`\sqrt{2\pi}`$。

## 1. 先优化阈值还是先取极限

固定素处，两个均值相同，记为 $`\mu`$。对任一列令 $`Z`$ 是抽到的指数减 $`\mu`$，$`Z_i`$ 为独立副本。记 $`T=m^{-1/2}\sum_i Z_i`$，并定义 $`f_t(x)=(t-x)_+`$。按 [648](648-height-canvasback.md) 的指数相加规则，该处的归一化费用系数恰为

```math
 \sup_{t\in\mathbb R}\left(\mathbb E f_t(T_D)-\mathbb E f_t(T_M)\right).
```

确实，整数阈值对应 $`t=(k-m\mu)/\sqrt m`$，两个网点之间差为仿射函数，网外两端为零。要把极限放进这个上确界，需控制所有 $`t`$。

## 2. 不除以标准差的替换误差

取固定光滑概率密度，支撑 $`[-1,1]`$，缩放到 $`[-\eta,\eta]`$ 并与 $`f_t`$ 卷积。因为 $`f_t`$ 是 1-Lipschitz，函数改变量至多 $`\eta`$。光滑函数的三阶导数至多 $`O(\eta^{-2})`$，由原函数二阶分布导数是单位点质量可见。

逐个用同方差中心正态变量替换 $`Z_i`$，允许零方差。条件于其余项后，泰勒展开到二阶，常数、一次及二次项均抵消。两种绝对三阶矩都至多常数乘 $`B_p^3`$，故加总并撤去平滑的误差至多

```math
 O\left(\eta+\frac{B_p^3}{\sqrt m\,\eta^2}\right).
```

取 $`\eta=B_p m^{-1/6}`$ 即可，$`B_p=0`$ 时无需替换。

## 3. 极值的方向

令 $`G`$ 为标准正态。$`\mathbb E f_t(\sigma G)`$ 关于 $`\sigma>0`$ 的导数为标准正态密度在 $`t/\sigma`$ 的值，直接在 $`G< t/\sigma`$ 上积分即得。导数非负，且同时在 $`t=0`$ 最大。由连续性允许一端标准差为零。若参照标准差更小，差的上确界在无穷远趋于零。否则最大值恰为标准差之差除以 $`\sqrt{2\pi}`$。两次替换误差一致，乘权加总即得 (1)。

**下一步。** 不再用零一表。把真因子对数权和右端权分别舍入成整数指数，利用移位和中心的相反符号令两表均值完全相同。检验方差差能否在不计算配对数的参照下直接给出冻结预算，并选择有限幂次。

Lean 核二阶抵消、平滑扰动、两表误差及尺度换算。张量、微分和概率替换为纸面证明。
