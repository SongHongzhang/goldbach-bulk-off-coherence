# 405 · 一个二阶矩阵与两个分裂素数余类

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightMint.lean)

沿用 [403](403-height-phasor.md) 的真实权、共同预筛与局部乘积参照。本篇把一批相位的两个实坐标表放入同一个二阶整数矩阵。两点距离和赋值尺度都取 1。有限处只有模 8 的 1 类和 5 类有损失，总共有 $`4m`$ 个这样的素数，其中 $`m\sim t/(2\log t)`$。所有标签可在给定区间内、读取各偶数之前选好。构造使用 Dirichlet GRH。

## 1. 先固定各个相位

记 $`L=\log t`$，取最小的正偶数 $`r=2m`$ 使 $`t/r\le L-3\log L`$。以 $`z_j`$ 遍历 $`z^r=-1`$ 的上半圆根。对每个根取常向量 $`\xi_p=z_j`$，记 403 中的两份实坐标为 $`a_j=\Re Z`$ 和 $`b_j=\Re Z^0`$。用 [401 第 1 节](401-height-wick.md) 的实部消去和 403 第 3 节对两表的绝对估计，有

```math
 \frac1m\sum_{j=1}^m (a_j-b_j)=f-g+O(1/t),\qquad
 g\ge1/2304-o(1). \qquad (1)
```

这里频率低于 $`r`$ 的正次数均消失，折回误差至多 $`\exp(t+r(1+\log(2L)-\log r)+o(r))=o(1/t)`$，大积另用原权尾界。全部坐标为 $`O(ht^3)`$。以下每一项只读取一个坐标，不先计算 (1) 的左边。

## 2. 每个坐标预配两个素数

置 $`A=ht^4,\ B=ht^{12}`$。在每个位置 $`j`$ 设两个独立的表，分别供 $`a_j`$ 与 $`-b_j`$ 使用。每个表含网格 $`x=k/t,\ |x|\le A/20`$ 的全部标签。每一标签是一对素数，要求

```math
 \begin{gathered}
 B\le p,q\le2B,\qquad p\equiv1,\ q\equiv5\pmod8,\\ \left|AB(1/q-1/p)-x\right|\ll 1/t.
 \end{gathered} \qquad (2)
```

不同位置、表、网格点所用的素数全都互异。证明如下。

取 $`U=t^6`$。据 [Goldston 与 Yıldırım 引述的 Prachar 界，式 (1.1)–(1.4)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2A642B29431D84EB19FB1FD635998E51/S0008414X00019465a.pdf#page=1)，在 [095](095-half-arc.md) 的 GRH 下，模 8 每个单位类在 $`(y,y+U]`$ 的 Mangoldt 和与 $`U/4`$ 之差，在 $`B\le y\le2B`$ 上的平方积分为 $`O(BU\log^2 B)`$。故没有该类素数的起点集合测度为 $`o(B)`$。确实，偏差达到 $`U/8`$ 者至多 $`O(Bt^2/U)`$，含高次素数幂的窗口起点至多占 $`O(U\sqrt B\log B)`$ 的测度。

在 $`[5B/4,3B/2]`$ 选 $`y`$，令

```math
 F_x(y)=\frac{By}{B-(x/A)y}.
```

两起点 $`y,F_x(y)`$ 都离大区间端点至少常数倍的 $`B`$，且 $`F'_x`$ 一致有正的上下界。故可要求第一个窗口有 5 类素数 $`q`$，第二个有 1 类素数 $`p`$，坏起点合计仍为 $`o(B)`$。已用素数至多 $`O(mAt)=O(ht^6)`$ 个，每个最多排除 $`O(U)`$ 的测度。为使这一步严格小于 $`B`$，保留 $`m=O(t/\log t)`$，总排除量为 $`O(ht^{12}/\log t)=o(B)`$。逐项选择即可。用 $`B(1/y-1/F_x(y))=x/A`$，以素数替代两起点只花 $`O(AU/B)=O(t^{-2})`$。这证明了 (2)。

## 3. 两点张量的局部损失

各表读出最接近目标坐标的网格点，取相应标签。将选中的 $`2m`$ 对素数相乘得 $`D`$，令 $`T=\mathrm{diag}(1,D)`$。记 $`\chi`$ 为模 8 的二次特征 $`(2/\cdot)`$。在本支撑上，$`\chi(p)=1,\ \chi(q)=-1`$。按 OpenAI 12 月 14 日稿的[两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，局部损失为

```math
 d_\ell(T)=
 \begin{cases}
 \log 2-\log(1+1/\ell), &\ell\mid D,\\ 0,&\ell\nmid D.
 \end{cases}
```

这里用到 $`D`$ 无平方因子。矩阵的几何值为 $`\log 2`$，上述局部损失与标量行列式的 $`v_\ell(D)\log\ell`$ 不同。合并 (1)、(2) 得到

```math
 \boxed{\displaystyle
 \frac{AB}{m}\sum_\ell\chi(\ell)d_\ell(T)
 =-\frac{AB}{m}\sum_{\ell\mid D}\frac{\chi(\ell)}{\ell}+O(A/B)
 =f-g+O(1/t).} \qquad (3)
```

的确两个余类各出现 $`2m`$ 次，常数项精确抵消，余下用 $`|\log(1+s)-s|\le s^2`$。所有标签处都只降一秩，单看秩损失数两边完全相同。有限处必须保留素数大小。矩阵对数高度为 $`\log\|T\|_{\rm F}=(4+o(1))mt`$。这个首项在要求整张表每次都使用 $`4m`$ 个互异素数且素数均不小于 $`h`$ 的范围内已达到下界。没有给出其他编码的下界。

因此对充分大的每个偶数，只要至少有一套合规的预选表使

```math
 \sum_{\ell\mid D}\frac{\chi(\ell)}{\ell}\le0,
```

就能排除 [376](376-height-rotor.md) 的无界失败列。事实上，沿这种列 (3) 迫使每套表的倒数和最终都大于 $`m/(1600AB)`$。这仍缺实质的方向估计。标签本身的模 8 分布由选择规则规定，不能当作独立的随机性。下一步检验标签的选择自由能否使其他低阶统计量失去方向信息。

Lean 核验局部损失公式的代数变形、对数误差、坐标逆变换、有限排除、误差合并及方向。素数分布、两点张量公式的应用、渐近估计及整体归约为纸面推导。