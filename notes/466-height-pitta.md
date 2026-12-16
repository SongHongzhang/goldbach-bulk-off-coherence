# 466 · 从四个非中心相位的阶恢复中心

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightPitta.lean)

沿用 [465](465-height-potoo.md) 的整数位置、$`P,Q,I_v,R_v,H,h,N,V`$，令 $`f(x)=\exp(2\pi i P(x))`$，$`r(x)=\gcd(x,Q)`$。先在各位置都介于 $`\sqrt n`$ 和 $`n`$ 之间的奇数上计算。

## 1. 差分保留哪些素数

取 $`g`$ 为正负二幂移位，$`x,x+g,\ldots,x+kg`$ 都在区间中。第 $`k`$ 阶前差的相位满足

```math
 \mathrm{ord}\left(\prod_{i=0}^k f(x+ig)^{(-1)^{k-i}\binom ki}\right)
 =\prod_{\substack{p\mid Q,\ p\ {\rm prime}\\p>k,\ p\mid\prod_{i=0}^k(x+ig)}}p. \qquad (1)
```

对 $`p\le k`$，该项的多项式次数 $`p-1<k`$，差分为零。对 $`p>k`$ 至多有一个位置被 $`p`$ 整除，因为 $`g`$ 互素于 $`Q`$。此位置的系数模 $`p`$ 不为零，由阶乘公式立即得到。各分母两两互素，故得 (1)。例如 $`k=2`$ 时三个位置中必有一个被三整除，阶为一不可能。$`k=3`$ 时则完全失去素数三。

写 $`x=v-y`$，比较 $`f(y)f(x+g)`$ 和 $`f(y)f(x)`$。商的阶为 $`r(x+g)r(x)`$。相等只检验两个右端同为素数，公共左端被消掉。即使再要求 $`y`$ 为素数，也只数到 [463](463-height-grebe.md) 的冲突，仍缺单边的方向。

## 2. 保留公共端点

取 $`g>0`$，写 $`d_\pm(y)=\mathrm{ord}(f(y)f(x\pm g))`$。由 465 第 1 节及 $`\gcd(x-g,x+g)=1`$，有

```math
 \gcd(d_+(y),d_-(y))
 =\gcd(Q,y\gcd(x+g,x-g))=r(y).
```

这里两数为奇数，公因子整除 $`2g`$。交换 $`x,y`$ 再做一次。令 $`W_{v,y}`$ 为以下两行的张量积，仍作一个行向量：

```math
 W_{v,y}=(d_+(y),d_-(y))\otimes(d_+(x),d_-(x)).
```

四个元素的最大公因数恰为 $`r(y)r(x)`$，即使二者有公因子也保留重数。每个元素不超过 $`n^4`$。在两个相距一的点上放行列指标，几何值为零，按[两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 得

```math
 \boxed{w_\lambda(v,y)=\exp\left(\sum_p P_{\lambda,p}(W_{v,y})\right)
 =[r(y)r(x)]^{-\lambda}.} \qquad (2)
```

这里每一处先取单行值，随后对各处求和。位置间的求和放在指数之外。

## 3. 同一套移位表

把 $`I_v`$ 缩到 $`I_v^\circ`$，要求 $`x,y`$ 距两个端点都大于 $`2\sqrt n`$。对 $`v=n`$ 取 $`g=2`$。对 $`v=n\pm2^j`$，若 $`j\ne1`$ 取 $`g=2`$，否则取 $`g=4`$，保证不用中心和数。此时有的辅助和数不在原移位表中，但只要检验 $`v=n`$，第 2 节确实只需 $`n\pm 2`$ 的两张表。若要所有 $`v`$ 一律只读原移位表，也可把 $`x,y`$ 分别看作中心 $`n`$ 的左端，各用 $`n\pm2`$ 恢复 $`r(x),r(y)`$。缩进后的端点足够，因 $`|v-n|\le\sqrt n`$。下面采用后一种。

设 $`U_v=\sum_{y\in I_v^\circ}w_\lambda(v,y)`$。每项在双素数时等于一，其余至多 $`3^{-\lambda}`$。取 $`\lambda=4\log H`$，得 $`U_v=R_v+O(\sqrt n+n/H^4)`$。所以对所有充分大偶数只须证明

```math
 \boxed{\Delta U\ge(\Delta M_{\rm arc}-n/2304)/H^2.} \qquad (3)
```

这里 $`\Delta`$ 与 [465 式 (3)](465-height-potoo.md) 相同。只看移位是否命中，不能恢复这些公因数。用完整相位的阶则已在测每个位置的试除结果。此区别解释了为什么 (2) 能恢复中心，但不能由 [430](430-height-gull.md) 的移位命中数据单独推出 (3)。下一步将尺度固定为一，检查只预先去掉多小的素数就足够，再核对应的全嵌入平均。

Lean 核验两个阶的公因数恒等式、相邻互素归约、唯一命中、二项式系数、标记及权误差。高阶差分、张量公式和渐近归约为纸面证明。
