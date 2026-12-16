# 452 · 换到单位圆，位移秩一和整性可以同时保留

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightShrike.lean)

[451](451-height-oriole.md) 的下限用到了两组实谱的分离。保留 [450](450-height-dipper.md) 的行列编号、位 $`b_{ir}`$、指数 $`e_{ir}=m-r-b_{ir}`$ 及 $`k=md`$。改用代数整数环后，可以在一张位移秩一的矩阵上令**每个子式都是二的非负整次幂乘全局单位**，并保持 450 的固定尺度读数。

## 1. 同时控制和与差

只按 $`R`$ 中的次序给候选位编号 $`l=0,\ldots,L_0-1`$，其中 $`L_0=m|R|`$。取

```math
 a=2L_0+1,\quad b=2a+1,\quad Q=ab,\qquad \xi=\exp(2\pi\mathrm i/Q).
```

对 $`0<|j|<2L_0`$，写 $`w=\xi^j`$。由 $`w^a,w^b\ne1`$，前者的 $`b`$ 项几何和、后者的 $`a`$ 项几何和都为零。模 $`w-1`$ 分别得 $`b`$ 与 $`a`$，故 $`w-1`$ 整除 $`b-2a=1`$。又因 $`Q`$ 为奇数，$`w`$ 的 $`Q`$ 项几何和中，除最后一项外两两配对，得到 $`1+w`$ 整除一个单位。后一结论也见 [282 第 1 节](282-axis-unit.md)。这里额外控制了差，以免行列式的分子在奇素处有损失。

取行标签 $`x_l=\xi^l`$，只保留 $`i\in S`$ 的行。列用全部候选位，置 $`y_l=\xi^{l+(1-b_{ir})L_0}`$。两边各自互异。列标签只用右侧数据，行标签只用候选顺序。

## 2. 每个子式的公式

行 $`l`$ 的位号记为 $`r_l`$，位值简记为 $`b_l`$。置

```math
 T_{lj}=\frac{2^{m-r_l}}{x_l+y_j},\qquad
 \mathrm{diag}(x)T+T\mathrm{diag}(y)=(2^{m-r_l})_l\,{\bf1}^{\mathsf T}.
```

只有 $`j=l,b_l=1`$ 时分母为二乘单位，其余均为单位，所以所有条目整。每个复嵌入下，$`|T_{lj}|\le 2^m Q`$，因为奇阶根的辐角距 $`\pi`$ 模 $`2\pi`$ 至少 $`\pi/Q`$。故 [12 月 14 日稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L191-L239) 所用的 $`h_\infty(T)=O(H)`$。

取等大行列子集 $`I,J`$，仍以原编号为标记。由 [449 的双 Vandermonde 公式](449-height-hoopoe.md)，分子中每个标签差都是单位，故有全局单位 $`u_{IJ}`$ 使

```math
 \boxed{\det T[I,J]=u_{IJ}\,2^{\sum_{l\in I}(m-r_l)-\sum_{l\in I\cap J} b_l}.} \qquad (1)
```

特别地没有零子式。逐行提出 $`2^{e_l}`$ 后的矩阵仍为整矩阵，且取同行编号作列的方块行列式为单位。直接用该块的伴随矩阵除以行列式，再清掉多余列，得到原矩阵整可逆列等价于 $`[\mathrm{diag}(2^{e_l}),0]`$。这不要求全环是主理想整环。也可先看模二。位一的行只在同号列为单位，消去后，位零的行列形成分子、分母均为单位的 Cauchy 子式。

## 3. 读取哪些量

所有奇素处都无损失。每个二进处的 Smith 指数相同，故距离一、尺度一的局部值指数 $`Z`$ 满足

```math
 2^m Z=\sum_l 2^{r_l+b_l}=d(2^m-1+N)+D.
```

由 (1)，设 $`\langle\cdot\rangle`$ 为对数域全部嵌入的均匀平均，则

```math
 \left\langle\log|\det T[I,I]|\right\rangle=(\log2)\sum_{l\in I}e_l .
```

取全部行时只看见各数中位一的总数，不能把这个数直接替换成各数之和。例如两位数 $`1,2`$ 只有位号不同。若 $`I_r`$ 只取位号 $`r`$，则可用 $`m`$ 个子式恢复

```math
 D=\sum_{r=0}^{m-1} 2^r\left(d(m-r)-
 \frac{\langle\log|\det T[I_r,I_r]|\rangle}{\log2}\right)-Nd .
```

两条读法都还缺 [450 式 (1)](450-height-dipper.md) 的下界。按 282 式 (2) 的证明，在匹配方块用奇异值的均方控制几何平均，再用指数函数凸性，对总矩阵已得

```math
 h_\infty(T)\ge \tfrac12\log k + \frac{\log2}{k}\sum_l e_l
 \ge \tfrac12\log k+\log(k/Z).
```

奇素处损失为零仍未消掉这段余量。下一步将上述核补成整套奇阶单位根，并用在二进处分裂的二次域调节行列因子，检查能否使实奇异值与右侧的位完全无关。

Lean 对整域核验几何和、整除、两种单位和有限算术。行列式公式、整变换、复嵌入高度和局部比较为纸面推导。
