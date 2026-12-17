# 624 · 一个公共根式把三种卷积送到每个真因子处

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightLongclaw.lean)

在 [623](623-height-greenfinch.md) 保留左标签 $`A(x)`$，重新选取右端。固定 $`d=8X`$ 和相同的循环反射。取全部素数 $`Y< p\le3X`$，令

```math
 I_p(x)=[p\mid A(x)],\qquad
 (W_1,W_2,W_3)=(P+G_*,G_*,G).
```

于是 $`I_p=F_p`$ 在 $`p\le T`$，且 $`\sum_{p>T}(\log p)I_p=G`$。右端三权都在 $`[0,H_0]`$，$`H_0=\log(4X)`$。卷积的取值点为实际偶数和 $`v`$。

**纸面定理。** 固定 $`C\ge10`$。有一对固定对角矩阵，中间只作反射置换，维数 $`3d`$。在每个 $`p`$ 处只用这个矩阵尺度一、二、三的局部值和两端各自数据，可以给出 $`U_{p,k}(v)`$，使

```math
 \boxed{\sum_p(\log p)\big|U_{p,k}(v)-(I_p*W_k)(v)\big|
 \ll_C XH^{-C},\qquad k=1,2,3.} \qquad (1)
```

所有上覆处一致，右端每个系数在每个复嵌入下的模都在一和某个绝对常数之间。代价是数域次数和读数精度。与 [581](581-height-broadbill.md) 的整行隔离不同，不要求某个素处的最低赋值恰好选中整行。

## 1. 三个幂和

映射 $`(t_1,t_2,t_3)\mapsto(\sum t_i,\sum t_i^2,\sum t_i^3)`$ 在 $`(1,2,3)`$ 的雅可比行列式为十二。逆函数定理给出绝对常数 $`\epsilon>0`$，对每个 $`y`$ 可以同时取 $`0< t_i(y)<4`$ 使

```math
 \sum_i t_i(y)^k=b_k+\epsilon W_k(y)/H_0,\qquad (b_1,b_2,b_3)=(6,14,36).
```

选同一个局部逆支。令 $`L=\lceil H^{C+4}\rceil,\ M=\lceil X\rceil L,\ \Omega=\prod_{Y< p\le3X}p`$，取

```math
 m_i(y)=\lfloor Lt_i(y)\rfloor,\quad
 R_i(y)=(\Omega^{1/M})^{m_i(y)},\quad
 T_v((x,i),(y,j))=[i=j][x+y=v] A(x)R_i(y).
```

全在 $`\mathbb Q(\Omega^{1/M})`$ 中且为代数整数。$`\log\Omega\ll X`$，故所称嵌入界成立。此域次数恰为 $`M`$，由任一所用素数的 Eisenstein 判别。没有把实数幂直接当作代数数。

## 2. 按行提取

写 $`\delta_p=\log p/\lceil X\rceil`$。在 $`p`$ 上每个位置，$`|R_i(y)|_p=\exp(-\delta_p m_i(y)/L)`$。按 [距离一直和公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L269)，设 $`E_{p,j}`$ 为尺度 $`j=1,2,3`$ 的局部值指数。则

```math
 D_{p,j}=\frac{\sum_{y,i}|R_i(y)|_p^j-E_{p,j}}{1-p^{-j}}
 =\sum_{x,i} I_p(x)|R_i(v-x)|_p^j.
```

尺度零不调用泛函，直接置 $`D_{p,0}=3N_p`$，其中 $`N_p=\sum_x I_p(x)`$。定义

```math
 U_{p,k}=\frac{H_0}{\epsilon}
 \left(\delta_p^{-k}\sum_{j=0}^k(-1)^j {k\choose j}D_{p,j}-b_kN_p\right).
```

由二项式，括号内第一项逐点取 $`((1-e^{-\delta_p m_i/L})/\delta_p)^k`$。底数在 $`[0,4]`$，与 $`t_i`$ 相差至多 $`1/L+8\delta_p`$。升到三次至多放大 48 倍。故单行误差为 $`O(HN_p(1/L+H/X))`$。因 $`A(x)`$ 整除非空标签的端点，

```math
 \sum_p(\log p)N_p=\sum_x\log A(x)\le3XH_0.
```

这就给出 (1)。这里是从精确值作代数运算。若各 $`E_{p,j}`$ 的绝对误差至多 $`\xi`$，最坏的逐行放大为 $`O(H(X/H)^3)`$，加权求和至多再乘 $`O(X)`$。例如 $`\xi\le X^{-5}`$ 仍足够。总高度不等式并未提供这种逐处精度。

## 3. 已知哪一阶

按 [587 式 (1)](587-height-turaco.md)，有

```math
 \sum_{Y< p\le T}(\log p)
 |U_{p,1}-c_p(1+B_Z(v/T))|\ll XH^{-10}.
```

取差 $`U_{p,1}-U_{p,2}`$ 得素端。要读出合数端的目标则用

```math
 \sum_{p>T}(\log p)U_{p,3}
 +2\sum_{Y< p\le T}(\log p)U_{p,2}
 = (G*G)(v)+2(F*G_*)(v)+O_C(XH^{-C}).
```

因此仍要在中心减移位时扣 [587 式 (3)](587-height-turaco.md) 的完整参照，保留 $`V^2\kappa,D_T,B_Z`$。一阶控制没有直接给出二、三阶的方向，三种幂和在第 1 节的开集内可以独立变化。实际输入还有 $`G_*=R_ZG`$ 和素端互斥等条件。

**下一步。** 去掉三种独立输入，只用真余因子的对数给右端赋权。检查余因子一与其余余因子的间隔能否让单一尺度分离素端，并确定所需尺度与误差。

Lean 核雅可比、行提取、二三次差分和误差代数。逆函数、根式、局部泛函与总误差为纸面证明。
