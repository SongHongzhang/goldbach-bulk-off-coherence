# 295 · 插值损失与三条腿的放置次序

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisLift.lean)

[294](294-axis-grid.md) 要让乘法矩阵和直积指标共用传输坐标。以下把不能共用的部分单独写成矩阵。使用该篇的 $`M,H,d,a,P,U,\theta`$，令 $`w=(d-a)_+`$，$`u_1=|U|`$，$`G=\mathbb Z/M\mathbb Z`$。

## 1. 被次数限制截去的插值向量

在参数 $`s`$ 处，先允许输入遍历次数小于 $`d`$ 的空间。对 $`p\in P`$，记 $`\alpha_p=\theta^{p-n/2}`$。若 $`x=p+s\in U`$，则

```math
 F_p=H/(X-\alpha_p)
```

属于该处乘法核。它只在对应根的局部环不为零，在那里是局部变量最高非零幂的单位倍。故这 $`g_s`$ 个向量独立，由 294 的秩计算知它们给出核的一组基。

限制到 $`\deg A< a`$ 时，须令最高 $`w`$ 个坐标为零。写 $`H=X^d+h_1X^{d-1}+\cdots`$，则 $`F_p`$ 的前几个降幂系数为

```math
 1,\quad \alpha_p+h_1,\quad \alpha_p^2+h_1\alpha_p+h_2,\ \ldots
```

同一个单位下三角变换把幂向量变为这些系数。于是以 $`Y=(s,i)`$ 作为一条腿，$`s\in G,0\le i< w`$，得到三腿张量

```math
 B=\sum_{p\in P,x\in U}\sum_{i=0}^{w-1}
 \alpha_p^i\, e_{(x-p,i)}\otimes e_x\otimes e_p .
```

按 $`Y`$ 对另两腿展平，其秩为

```math
 R=\sum_s\min(w,g_s),\qquad
 V_2(T_+)=M\min(a,d)+R . \qquad (1)
```

各块是截短的 Vandermonde 矩阵，模二进处仍同秩。对 $`s`$ 作离散傅里叶变换后，第 $`t,i`$ 行系数为 $`\theta^{tx+(i-t)p-in/2}`$。故也可用频率之和被限制的二维傅里叶矩阵。若 $`w=0`$，张量为零，下文先设 $`w\ge1`$。

## 2. 把差值指标放在中间

用 12 月 14 日稿的[位置公理和凸性](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L837-L846)。记 $`\Pi`$ 为几何泛函或任一二进局部泛函，后者可用任意正尺度。$`0< t<1`$。将 $`P,Y,U`$ 依次置于 $`0,t,1`$，有

```math
 \Pi=t\log m+(1-t)\log u_1 . \qquad (2)
```

凸性和两次端点展平给上界。下界只投影到 $`i=0`$，按 $`p`$ 递增、$`x`$ 递减排列。由于差值都可取在长度小于 $`M`$ 的同一整数区间中，固定 $`s`$ 是反序部分双射。应用 [200 式 (1)](200-sum-pivot.md)，在整个直积上取均匀分布即达上界。于是带宽 1 与带宽 $`m`$ 在这里无法区分。

## 3. 把差值指标移到外侧

改将 $`Y,U,P`$ 依次置于 $`0,t,1`$。记 $`r_0=u_1\min(w,m)`$。则

```math
 \boxed{t\log r_0+(1-t)\log m\le\Pi
 \le t\log R+(1-t)\log m.} \qquad (3)
```

上界仍用凸性。为证下界，在二进剩余域按中腿 $`x`$ 取切片 $`A_x`$，输入列为 $`p`$。对任意列子空间 $`V`$，阶梯基的首个非零列组成集合 $`S`$。固定 $`x`$ 时，向量的首列 $`p`$ 给最大差值块 $`s=x-p`$，块内向量是 $`(\alpha_p^i)_i`$ 的非零倍。按整数差值排序。对同一首块，任取不超过 $`w`$ 个不同的首列就给出独立首向量。因此

```math
 \dim\sum_x A_x V\ge \sum_s\min(w,g_s(S))
 \ge\frac{r_0}{m}\dim V,\qquad
 g_s(S)=|\{p\in S:p+s\in U\}| .
```

末步用 $`\sum_s g_s(S)=u_1|S|`$ 和 $`g_s(S)\le m`$。套用 [200 第 3 节](200-sum-pivot.md) 的矩形收缩，在该节把行数参数取为下界 $`r_0`$、列数取 $`m`$。输出实际行数可以更大，概率估计只用刚才的像维数。有限剩余域大小替代该节的素数，收缩矩阵可整提升。得到单位子式，同时给出几何下界。

固定 $`t`$，由于 $`u_1\asymp M`$，$`R\le Mw`$，(3) 表明

```math
 \boxed{ \exp(\Pi)=o(mM^t)
 \quad\Longleftrightarrow\quad w=o(m).} \qquad (4)
```

零张量取指数 0，故 (4) 无需正带宽假设。它把 [290 式 (5)](290-axis-jet.md) 换成外侧放置的上界。尚未得到独立上界，尤其不能用 (2) 的中间放置替代。下一步查 (3) 两端的差能否用各列子集的像维数精确计算。

[AxisLift.lean](../lean/AxisLift.lean) 严格验证八条有限声明，限标准三公理子集，包括根因子、核向量、系数递推、维数合并、频率及扩张下界的数值部分。插值基、三腿放置及渐近等价为纸面证明，原题未证。
