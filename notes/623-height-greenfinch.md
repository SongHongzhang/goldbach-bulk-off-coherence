# 623 · 同一反射的两个辅助素处保留交叉项，原素处只见重合

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightGreenfinch.lean)

对 [587](587-height-turaco.md) 的两个卷积分别写

```math
 (f_2,g_2)=(G,G),\qquad (f_3,g_3)=(F,G_*),\qquad H_0=\log(4X).
```

端点均限于 $`[1,3X]`$，其余置零。令 $`d=8X`$，以下用循环群 $`\mathbb Z/d`$，反射 $`y=v-x`$。由于非零端点之和至多 $`6X`$，实际和数上没有绕回项。用 $`A(x)`$ 表示 $`F,G`$ 计入的不同素因子之积，$`B(y)`$ 为 $`G`$ 计入的素因子之积。空积为一。

## 1. 一个置换能保留全部原素处

在距离一的两点放矩阵 $`T_v(x,y)=[x+y=v]A(x)B(y)`$。按 [OpenAI 12 月 14 日稿的直和公理与矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L269)，几何值是 $`\log d`$，素数 $`p`$ 处的局部值指数是

```math
 E_p=\sum_x |A(x)B(v-x)|_p^\lambda .
```

把两个端点各自的和减去再加回 $`d`$，恰为

```math
 (1-p^{-\lambda})^2\#\{x:p\mid A(x),\ p\mid B(v-x)\}.
```

非零交叉项要求 $`p\mid v`$ 且 $`p>T`$。对全部实际重合位置的并集 $`I`$，有 $`|I|\ll XH/T`$。因而原素处同时测量，只能直接取得这部分重合。

更具体地，保留 $`I`$ 上的反射配对，其余任意重配，使左、右非单位标签彼此错开。这总能做到，因两端非单位标签只能在 $`[1,3X]`$，两支撑大小之和小于 $`d`$。如此保留了每个原素处、每个正尺度的局部值以及行列式绝对值，两个交叉和却都至多 $`O(XH^3/T)`$。这里改变了配对规律，不能用作原题反例。

## 2. 端点只编码一次

固定 $`C>0`$，令 $`M=\lceil H^{C+3}\rceil`$。对 $`p=2,3`$ 与 $`0\le t\le H_0`$ 置

```math
 a_p(t)=\left\lfloor\frac{-M\log(1-t/(2H_0))}{\log p}\right\rfloor,\qquad
 u_p(t)=p^{a_p(t)/M}.
```

在每个左端 $`A(x)`$ 上乘入 $`u_2(f_2(x))u_3(f_3(x))`$，每个右端同样按 $`g`$ 乘入，得到 $`\widetilde T_v`$。这些是 $`\mathbb Q(2^{1/M},3^{1/M})`$ 中的代数整数，域次数至多 $`M^2`$。在每个嵌入下每个乘因子的模至多二，故总的无穷处高度增加至多 $`\log16`$。在辅助素数以外均为单位，原读数全部保留。

**纸面定理。** 记 $`\widetilde E_p(v)`$ 为新矩阵在 $`p`$ 上任一处、尺度一的局部值指数。对所有实际和数同时有

```math
 \boxed{(f_p*g_p)(v)=4H_0^2\left(
 \widetilde E_p(v)-d+
 \frac{\sum_x f_p(x)+\sum_y g_p(y)}{2H_0}
 \right)+O_C(XH^{-C})\qquad(p=2,3).} \qquad (1)
```

证明只须在对应上覆处用 $`|p|_p=p^{-1}`$，所以 $`|u_p(t)|_p=1-t/(2H_0)+O(1/M)`$，另一个辅助因子及原标签均为单位。置换行列后取距离一的直和，逐项展开乘积。总误差乘 $`4H_0^2`$ 后为 $`O(dH_0^2/M)`$。每个嵌入和上覆处都已核对，无需选择特别的概率实现。

令 $`\mathcal D_n`$ 表示中心减题定移位平均。式 (1) 的常数与两边际消失。由 [576 第 3 节](576-height-fantail.md) 和 587 式 (3)，

```math
 \frac{J(n)}n=\mathfrak S(n)-a_0(n)
 +\frac{4H_0^2}n\mathcal D_n(\widetilde E_2+2\widetilde E_3)
 -\frac{\mathcal D_n A_4}{n}+o(1).
```

此处 $`A_4`$ 保留 $`V^2\kappa,D_T,B_Z`$。相比 [588](588-height-fairywren.md)，这里不需要随机舍入，两个卷积分开读取，并保留真因子标签。

## 3. 为什么总高度不够

在本构造中，每个非零系数在所有复嵌入的模相同。记这些模为 $`c_i`$。由算术平均不小于几何平均，逐处取对数再求和，

```math
 \sum_p(\log d-\log\widetilde E_p)
 \le d^{-1}\sum_i\log c_i
 \le h_\infty(\widetilde T_v)-\tfrac12\log d .
```

第一步对各素数用乘积公式，此处所有上覆处的模相同。中项完全由边际决定，即使将两端任意重配也不变。因而直接用[同时比较](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L186-L239)的总高度上界，甚至减去这里的半个对数维数，仍不能排除第 1 节的错配。辅助处读出了交叉项，尚须独立估计其方向。

下一步尝试在原素数处保留行号，把右端信号同时送到每个行号，检验 [587 的逐行互抵](587-height-turaco.md) 能否约束同一矩阵上的两种不同读数。

Lean 核局部极化、仿射展开、误差求和与错配数量。泛函应用、数域与渐近为纸面证明。
