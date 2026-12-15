# 249 · 一个例外特征值能在中心占多少质量

2026-12-16 · [题面](../README.md) · [Lean](../lean/ResidualGram.lean)

沿用 [248](248-shared-prime.md) 的素数轴、归一化内积和删列后的 $`\mathcal J`$。记 $`\Pi_w`$ 为本和数 $`d>1`$ 的列空间投影，$`\Pi`$ 为全部和数对应列空间之和上的正交投影。令

```math
 f_w=(1-\Pi_w)C_w,\quad r_w=(1-\Pi)C_w,\qquad
 G_{wu}=\langle r_w,r_u\rangle,\quad d_w=G_{ww}.
```

**结论。** 记 $`D_0=\mathrm{diag}(d_w)`$。有某个固定多项式 $`P`$ 使

```math
 d_w=s_wK-R_w+\mathcal E,\quad
 |G_{wu}|\le\mu=P(h)/H\quad(w\ne u).
 \qquad (1)
```

这里 $`H=\log n,\ h=\log H`$。对角误差比任意固定 $`h`$ 负幂小，未把它当作 $`O(\mu)`$。下文中 $`P`$ 可放大。

## 1. 先扣本块，再扣公共投影

由 248 第 4 节，$`\|\Pi f_w\|^2\le\mu`$，这是在同一清单上两次极小值的实际差。因 $`r_w=(1-\Pi)f_w`$，有

```math
 G_{wu}=\langle f_w,f_u\rangle-\langle\Pi f_w,\Pi f_u\rangle .
```

第二项由 Cauchy 至多为 $`\mu`$。在第一项展开两个投影。由 248 式 (3)，各本块拟合系数的模型范数至多为 $`P(h)`$，故含拟合列的三项都由 248 式 (4) 控制。余下 $`0\le C_w C_u\le F_w F_u`$，由 248 式 (2) 在 $`d=e=1`$ 同样得到 (1)。对角沿用该篇式 (1)。

更精细地，令 $`P_w=F_w-C_w`$ 为素数对指示，$`q=(\sum_{d\in\mathcal J}1/\varphi(d))^{-1}`$，$`S`$ 为 [240 第 1 节](240-dual-sieve.md) 正交公式限于 $`\mathcal J`$ 的最优权，记 $`A_w=F_w S(x_w)`$。则对异块

```math
 \begin{aligned}
 G_{wu}={}&c_{wu}q^2-\langle A_w,P_u\rangle-\langle P_w,A_u\rangle\\[2pt]
 &+\langle P_w,P_u\rangle-\langle\Pi f_w,\Pi f_u\rangle+\mathcal E/H .
 \end{aligned}\qquad (2)
```

确实 $`\Pi_wP_w=0`$。全粗单块残差 $`(1-\Pi_w)F_w`$ 的模型系数与 $`S`$ 的距离为 $`\mathcal E`$，因为 [242](242-gram-prune.md) 的相对二次型界将其模型平方范数夹在 $`q`$ 与 $`q+\mathcal E`$ 之间，再用正交配方。以 $`A_w`$ 代入异块时，用 248 式 (4) 可保留额外的 $`1/H`$，其中 $`P_u\le F_u`$。最后 $`\mathbb E S=q`$，两份显式列相乘用 248 式 (2)。这里混合项仍含一对真素数，正号交项要求 $`y,w-y,u-y`$ 都是素数。不能用全粗筛主项替换这三项。

## 2. 非对角项在什么测试下消失

写 $`m=|\mathcal W|=H/\log 2+O(1)`$，$`E=G-D_0`$。直接平方求和得

```math
 \|E e_w\|_2^2\le(m-1)\mu^2,\qquad
 \|E\|_{\rm HS}^2\le m(m-1)\mu^2.
```

- 对任意 $`k`$ 个和数上的单位向量，二次型误差至多 $`(k-1)\mu`$，用 $`\|x\|_1^2\le k`$ 即可。即使测试随数据选取，$`k\le H^{1-\epsilon}`$、固定 $`\epsilon>0`$ 时仍趋零。
- 对 $`E`$，绝对值至少为 $`t>0`$ 的特征值至多 $`m(m-1)\mu^2/t^2`$ 个，按重数计。它们的联合谱投影在任一坐标上的对角元至多 $`(m-1)\mu^2/t^2`$，包括中心。
- 对 $`G`$ 本身，取标准正交特征向量 $`v_j`$、特征值 $`\lambda_j`$，则

```math
 \sum_j |v_j(w)|^2(\lambda_j-d_w)^2
 =\|(G-d_w I)e_w\|_2^2\le(m-1)\mu^2. \qquad (3)
```

因此对任意 1-Lipschitz 实函数，$`\psi(G)_{ww}`$ 与 $`\psi(d_w)`$ 之差至多 $`\sqrt{m-1}\mu`$，由谱展开和 Cauchy 即得。对全部坐标平均，也控制特征值分布与对角元分布的测试差。若在 (3) 左侧只看与 $`d_w`$ 相距至少 $`t`$ 的特征值，其总坐标质量同样至多 $`(m-1)\mu^2/t^2`$。

单从 (1) 的非对角界不能推出算子范数趋零。例如 $`I+\mathbf1\mathbf1^\top/m`$ 的非对角部分在常向量上的特征值为 $`1-1/m`$。这是对估计强度的测试，未声称该矩阵来自素数。

## 3. 两份行轴带相同和数标签

取另一份独立的行轴，在其上用单位列 $`b_w=F_w/\|F_w\|`$，由 248 的全粗估计，异块内积也至多 $`P(h)/H`$。列 $`r_w\otimes b_w`$ 的 Gram 矩阵 $`G'`$ 满足

```math
 G'_{wu}=G_{wu}\langle b_w,b_u\rangle,\qquad
 \|G'-D_0\|_{\rm op}\le P(h)/H .
```

这是因为对角不变，非对角每项多一份节省，最大绝对行和已足够。故这种复制在全维单位向量上也只读到对角二次型加趋零误差，不能靠交叉项补固定余量。这不涵盖共用同一个行变量的收缩。下一步在**单一行轴**先处理 (2) 中全粗部分及公共投影，检验例外特征值还可能来自哪一类真素数项。

[ResidualGram.lean](../lean/ResidualGram.lean) 严格通过 6 条有限声明，限标准三公理的子集，覆盖正交消去、投影内积、行平方和、尾部质量、中心矩和张量单项。渐近估计与谱分解应用是纸面推导。[241 式 (4)](241-axis-cap.md) 及原命题未证。
