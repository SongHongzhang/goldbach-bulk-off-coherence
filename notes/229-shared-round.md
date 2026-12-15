# 229 · 所有和数共用一份整数除数清单

2026-12-16 · [题面](../README.md) · [Lean](../lean/SharedRound.lean)

沿用 [228](228-split-depth.md) 的两个区间。右端原先要将对数权乘以 $`m=\lfloor\sqrt H\rfloor`$ 再逐行取整。这里将选择移到除数上，每个除数只决定一次，所有位置和所有和数共用。直接用整数系数，保留两块的原支撑限制。

## 1. 同时选择的有限引理

给定有限实向量族 $`a_d`$ 和 $`0\le q_d\le1`$。存在 $`b_d\in\{0,1\}`$，使

```math
 \left\|\sum_d(b_d-q_d)a_d\right\|_2^2\le\sum_d\|a_d\|_2^2. \qquad (1)
```

按任意次序，若当前误差为 $`x`$，加入 $`a=a_d`$ 时在 $`x-qa`$ 和 $`x+(1-q)a`$ 之间选平方范数较小者。两者按 $`1-q,q`$ 加权的平方范数平均为 $`\|x\|^2+q(1-q)\|a\|^2`$，逐步相加即可。这里每一步只看已处理列的累计误差。

## 2. 除数越大，单列越短

向量坐标是中心与全部移位 $`w`$。用 [227](227-mirror-parity.md) 和 228 的相同保留行，写 $`c=C_>/H,\ o=O/H`$，用 $`I(y)`$ 指示右端 $`R_Y(y)=1`$ 且 $`\omega(y)`$ 为偶数。取 $`1< d\le\sqrt n`$，只取不含 $`\le Y`$ 素因子的平方自由数，置

```math
 q_d=1-2\log d/H,\qquad
 a_d(w)=\mu(d)\sum_{\substack{x+y=w\\\text{保留行}\\d\mid y}} c(x)I(y).
```

$`d=1`$ 的系数本来就是 1，直接取 $`b_1=1`$，不进入 (1)。这点使其余列都满足 $`d>Y`$。每列每个坐标至多累加 $`2n/Y`$ 项，所以

```math
 \sum_d |a_d(w)|^2
 \le\frac{2n}{Y}\sum_{x+y=w}\tau(x)^2\tau(y)
 \ll \frac{n^2 H^9}{Y}.
```

末步用 Cauchy 及 $`\tau^4\le\tau_{16},\ \tau^2\le\tau_4`$，对数指数为 $`(15+3)/2`$。坐标数 $`N+1\ll H`$，故 (1) 的选择逐坐标都有

```math
 H^2\left|\sum_{d>1}(b_d-q_d)a_d(w)\right|
 \ll n H^7/\sqrt Y=o(n). \qquad (2)
```

这只估计更换清单的误差。此前对数和预筛的误差仍按 228 计算。按 $`d`$ 递增并在平局时取 0 可固定选择。两种平方范数之差为 $`2\langle x,a\rangle+(1-2q)\|a\|^2`$。乘 $`H`$ 后是整数系数的整数对数之和，可通过比较两个正整数乘积判号。无须假定实数黑箱，也不主张乘积规模小。

## 3. 去掉整体放大

取 $`\mathcal L=\{d:b_d=1\}`$，只含上述候选及 1。令

```math
 e_{\mathcal L}(y)=I(y)\sum_{\substack{d\in\mathcal L\\d\mid y}}\mu(d),
 \qquad z(x,y)=o(x)o(y)-2c(x)e_{\mathcal L}(y).
```

由 (2) 和 228 第 1 节对 $`W`$ 的线性替换，逐和数有

```math
 (P*P)(w)=H^2\sum_{x+y=w}^{*}z(x,y)+o(n).
```

星号沿用本篇保留行。右端的两项均只在双合数上出现。用 [224 第 3 节](224-smooth-blocks.md) 的正负方向表，中心复制 $`N|z|`$ 份，各移位复制 $`|z|`$ 份。每个非零位置的双偶位已知，故也可用常数零代替表内两个 $`B`$ 的奇偶位。仍按 [12 月 14 日稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 取二进尺度 1。记行数 $`b`$，总扣除数 $`a`$，局部值的指数 $`L`$，则

```math
 b\ll\frac{nN}{H^2}v^{O(1)}=o(n),\qquad
 \frac{J(n)}n=\Delta(n)+\frac{H^2}{nN}(2L-b-a)-S+o(1).
```

行数估计使用 $`|z|\le3\tau(x)\tau(y)`$ 及 [217](217-ternary-pair.md) 的双粗矩。仍缺对某个固定 $`\eta>0`$ 逐大偶数的

```math
 \boxed{2L-b-a\ge\frac{nN}{H^2}(S-\Delta(n)-1/1152+\eta).} \qquad (3)
```

选择清单只保留原配对，无法凭此推断其方向。若要对清单全体证明 (3)，须注意任意选择未必满足 (2)。下一步检验能否将选择限制到一个截点，或用另一种奇数层替换避免选择。

[SharedRound.lean](../lean/SharedRound.lean) 按 [009](009-marks.md) 严格通过 4 条声明，仅用标准三公理的子集。第 1 节包括任意有限指标集上的存在性已核验。第 2、3 节的解析应用为纸面证明，原题未证。
