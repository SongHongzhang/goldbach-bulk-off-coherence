# 346 · 在同一标签空间上反射，保留均值的方向

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightCayley.lean)

[344](344-height-cross.md) 讨论独立标签的交叉平均。这里改为对整张取值表作线性变换。使用 [Kothari 与 O’Donnell 第 3 节](https://arxiv.org/pdf/2208.07544#page=12) 的相位和反射，保留谱角的符号。再用有限三角和把方向变成整数的固定比例比较。

结果所计的是反射和对角矩阵的连乘次数。生成表、在全部坐标上同时操作、读取余数都另计。此处没有减少独立抽样所需次数的结论。

## 1. 把输入变成短表

取 [345](345-height-multi.md) 的修正概率和 $`Z`$，令 $`k=\lceil\log h\rceil+2`$。将 $`Z`$ 截到该文第 5 节的区间，再向下取成 $`1/65536`$ 的整数倍。合并相同数值，记为 $`x_i`$。不同值至多 $`O(h k^2)`$ 个。按固定次序将累计概率向下取成 $`1/B`$ 的整数倍，$`B`$ 为区间 $`[h^4,2h^4)`$ 内的 2 的幂。取相邻差，删掉零权坐标，得正概率 $`\pi_i`$。

总变差 $`O(hk^2/B)`$，对一、二阶矩的影响分别为 $`O(h^2k^4/B)`$、$`O(h^3k^6/B)`$，均趋零。因此对某个固定 $`A\ge1`$，

```math
 \mathbb E_\pi x^2\le A^2 h^2,\qquad
 |\mathbb E_\pi x-J(n)/n-1/2304|\le1/65536+o(1).
```

若原题在任意大的偶数失败，沿这些数最终 $`\mathbb E_\pi x<-1/4096`$。设 $`y=x/(100Ah),\ m=\mathbb E_\pi y`$。此时 $`m<-\delta`$，其中 $`\delta=1/(409600Ah)`$。总有 $`\mathbb E_\pi y^2\le10^{-4}`$。

## 2. 方向在谱角的哪一侧

在以 $`\pi`$ 加权的复欧氏空间中，$`e`$ 为全 1 向量，$`P f=e\mathbb E_\pi f`$。令

```math
 D_{ii}=\frac{1-\mathrm i y_i}{1+\mathrm i y_i},\quad
 R=2P-I,\quad U=RD.
```

$`D`$ 为对角阵，$`U`$ 酉。直接计算

```math
 (U-I)(e+\mathrm i y)=-2\mathrm i m e.
```

写 $`\rho`$ 为 $`e`$ 的谱概率，角 $`t\in(-\pi,\pi]`$ 对应特征值 $`\lambda=e^{\mathrm i t}`$。若 $`m\ne0`$，特征值 1 处 $`e`$ 的投影为零。在其他特征空间上，记 $`e_\lambda,y_\lambda`$ 为相应投影，有

```math
 \left(1+\frac{2\mathrm i m}{\lambda-1}\right)e_\lambda
   =-\mathrm i y_\lambda,\qquad
 1+\frac{2\mathrm i m}{\lambda-1}=1+m\cot(t/2)-\mathrm i m .
```

取模平方求和得

```math
 \int (1+m\cot(t/2))^2\,d\rho(t)\le10^{-4}.
```

所以除至多 $`4\cdot10^{-4}`$ 的质量外，$`-3/2\le m\cot(t/2)\le-1/2`$。当 $`|m|\ge\delta`$ 时，这些角与 $`m`$ 异号，且 $`\delta/2\le |t|\le\pi/2`$。下界用 $`|t|\ge 2\arctan(2|m|/3)`$ 和 $`|m|\le1/100`$。这里用的是整段谱质量，不要求单个特征向量有大投影。

## 3. 用双对数阶的连乘次数判别方向

令 $`L=\lceil1000/\delta\rceil`$。取 $`\mathrm{sgn}(\sin t)`$ 的 Fejér 平均

```math
 F_L(t)=\sum_{\substack{1\le j< L\\ j\ {\rm odd}}}
 c_j\sin(jt),\qquad c_j=\frac4{\pi j}(1-j/L).
```

此处公式分母中的 $`\pi`$ 是圆周率。直接积分可得正弦系数，卷积核是 $`L^{-1}|\sum_{a=0}^{L-1}e^{\mathrm i a t}|^2`$，归一化积分为 1，故 $`|F_L|\le1`$。在 $`0<|t|\le\pi`$ 核至多为 $`\pi^2/(Lt^2)`$。因此距跳点至少 $`\delta/2`$ 时，逼近误差至多 $`4\pi/(L\delta)<1/10`$。

用 $`v_0=e,\ v_j=Uv_{j-1}`$ 计算

```math
 T=\sum_{j\ {\rm odd},\ 1\le j< L} c_j\,\mathrm{Im}\,\mathbb E_\pi v_j
 =\int F_L(t)\,d\rho(t).
```

故 $`m\le-\delta`$ 时 $`T\ge3/4`$，$`m\ge\delta`$ 时 $`T\le-3/4`$。对更小的均值无需判号。

## 4. 共用二进分母

取 $`L^2\le Q<2L^2`$ 的 2 的幂。将 $`D`$ 的实部、虚部分别向零取成 $`1/Q`$ 的整数倍，将 $`c_j`$ 向下取成同样的倍数。所得矩阵与系数记为带波浪号的量，$`R`$ 保持不变。新对角阵仍为压缩映射，故逐步替换后

```math
 \|\widetilde v_j-v_j\|_{2,\pi}\le 2j/Q,\qquad
 |\widetilde T-T|\le L/Q+\sum_{j=1}^{L-1}\frac{4}{\pi j}\frac{2j}{Q}
 =O(1/L).
```

这一步的误差小于 $`1/8`$ 时，所需方向仍有固定间隔。每步分母整除 $`BQ`$，取均值和正弦系数再用一份 $`BQ`$。所以

```math
 2^b=(BQ)^L,\quad K=2^b\widetilde T\in\mathbb Z,\quad
 b=O(h\log h),\qquad |K|\le(9/8)2^b .
```

一个新的充分条件是对所有充分大偶数证明

```math
 \boxed{K\le2^{b-1}.} \qquad (1)
```

若原题沿无界偶数列失败，则沿该列最终 $`K>(5/8)2^b`$。整数 $`K`$ 可在任一奇素数处直接按上述递推计算剩余，复数部分作为两个坐标运算即可。取乘积大于 $`4\cdot2^b`$ 的前若干奇素数，用居中剩余唯一恢复 $`K`$，素数上限 $`O(b)`$ 由素数定理保证。

这只压缩了最终比较所需的整数大小。取整后的直方图仍含原先的算术信息。下一步检验保留模素数的轨道时，能否由局部值给出 (1) 的方向，特别是分母中的 2 在哪些步骤会损失信息。

[HeightCayley.lean](../lean/HeightCayley.lean) 严格核验十条有限声明，包括反射、谱投影代数、角度条件和误差间隔。矩估计、谱论、三角逼近和整数归约为纸面证明。原题未证。
