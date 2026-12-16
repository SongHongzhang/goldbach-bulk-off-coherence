# 476 · 用相邻两层的整数向量同时给中心下界和移位上界

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightLimpkin.lean)

回到 [474](474-height-teal.md) 的整数循环矩阵 $`P_v`$，允许 $`5\le B\le H`$。本篇用重标前的坐标。关键是把各轴步长固定为二。中心与移位在同一轴不能同时双命中，于是可以用相反的符号，不必知道任何一张表的素数对数。

## 1. 一个向量

在 $`B<p\le\sqrt n`$ 的素数中任取非空集合 $`E`$，记 $`m=|E|`$，$`r=\lfloor m/2\rfloor`$。对每个 $`p\in E`$ 取 $`s_p=1-2[p\mid n]`$。写 $`e_p`$ 为该轴的单位步，$`\delta_z`$ 为群上坐标向量。取整向量

```math
 w=\sum_{\substack{U\subseteq E\\ |U|\in\{r,r+1\}}}
 \left(\prod_{p\in U}s_p\right)\delta_{2\sum_{p\in U}e_p}.
```

可以从张量积 $`\bigotimes_{p\in E}(\delta_0+t s_p\delta_2)`$ 提取相邻两次的系数再相加，其余轴全放在零点。这里直接构造向量，不假设分置的指数可以免费缩并。有限 Fourier 变换下 $`|\widehat w|^2`$ 归一后是同一个非负概率权。

设 $`M_p(v)`$ 为 [473](473-height-bunting.md) 中支撑恰为单素数 $`p`$ 的行数。则

```math
 \boxed{\frac{w^{\mathsf T}P_v w}{w^{\mathsf T}w}
 =R_v+\rho_m\sum_{p\in E,\ p\mid v}s_p M_p(v),\qquad
 \rho_m=\frac14+\frac1{4(2r+1)}.} \qquad (1)
```

逐行看平移。集合外步长必须为零。集合内从零或二到零或二，步长一不可能，步长二只能从零到二，因为模数至少为七。因此若非空支撑有贡献，所有命中都必须是双命中，且每命中一轴就升一层。只取两个相邻层，所以仅能命中一轴。单轴 $`p`$ 的双命中恰要求 $`p\mid v`$ 和该行有标记 $`p`$。若取相反的平移约定，只须交换始末两点。

在下层不含 $`p`$ 的 $`U`$ 有 $`\binom{m-1}r`$ 个，和加上 $`p`$ 后的坐标作乘积各得 $`s_p`$。除以向量的平方范数即得

```math
 \frac{\binom{m-1}r}{\binom mr+\binom m{r+1}}
 =\frac{(m-r)(r+1)}{m(m+1)}=\rho_m .
```

## 2. 同一权下的方向

每个奇素数若整除 $`n`$，就不整除任何 $`n\pm 2^j`$。于是 (1) 在中心给下界，在每张移位给上界。仍以 $`A`$ 表示移位平均，得到

```math
 \begin{aligned}
 D_E&=\sum_{p\in E,\ p\mid n}M_p(n)
   +A\sum_{p\in E,\ p\mid v}M_p(v)\ge0,\\ \frac{w^{\mathsf T}(\Delta P)w}{w^{\mathsf T}w}
 &=\Delta R-\rho_m D_E\le\Delta R.
 \end{aligned} \qquad (2)
```

故对某个可随 $`n`$ 选的集合，有以下充分条件

```math
 \boxed{w^{\mathsf T}(\Delta P)w \ge (w^{\mathsf T}w)(\Delta M_{\rm arc}-n/2304)/H^2.} \qquad (3)
```

这只需检验一个实方向，由 [465 第 3 节](465-height-potoo.md) 转移。它不声称过半惯性，也不对任意向量成立。

## 3. 哪一部分可能超支

在移位一侧，对任何 $`E`$ 都有

```math
 \frac{H^2}n A\sum_{p\in E,\ p\mid v} M_p(v)=o(1)
 \quad(B\to\infty).
```

事实上 [475 第 1 节](475-height-eider.md) 的筛界给出每个 $`p\le H^8`$ 的归一上界 $`O(W(v)/p)`$。对 $`p>H^8`$，数 $`x`$ 的倍数，因 $`p\mid v`$，合计至多 $`O(nH^{-7})`$ 行。令 $`f(v)=(v/\varphi(v))^3`$，则 $`W(v)\le f(v)`$ 且

```math
 W(v)\sum_{p\mid v,\ p>B}\frac1p
 \le f(v)\left(\prod_{p\mid v,\ p>B}(1+1/p)-1\right).
```

右侧按平方自由除数展开，系数非负，支撑在含大于 $`B`$ 的素因子的除数上，系数至多为 $`f^2`$ 展开的对应系数。按 [106 第 3 节](106-critical-band.md) 截到 $`\exp(H^\eta)`$，固定充分小的 $`\eta>0`$，截尾与周期余项均为 $`o(1)`$。余下受该节收敛的乘法阶级数在 $`d>B`$ 上的尾控制，即得。

中心一侧只有 $`O(W(n)\sum_{p\in E,\ p\mid n}1/p+H^{-5})`$ 的直接上界。若把 $`E`$ 取为全部轴，能否忽略这项须用真实系数检验。下一步在含一段指定素因子的中心上考察 $`x=pP,y=pP'`$，比较这些行与实际主弧的余量。(3) 仍待证。

Lean 核验局部步长、层数、符号、二项式比值中的代数、加权和及方向。整向量构造、谱解释、筛与渐近为纸面证明。
