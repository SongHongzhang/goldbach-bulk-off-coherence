# 836 · 辅助弧的共同能量排除了临界点

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepShift.lean)

[835](835-height-stepspan.md) 在临界点得到随宽度数增加而退化的下界。这里直接计算弧外内积。辅助弧从双因子权和素数权中扣去了几乎相同的能量，却使临界条件向有利于证明障碍的方向移动。**这仍是对整体取绝对值的限制。**

## 1. 结论

取 [832](832-height-stepcommon.md) 中充分小的固定 $`\alpha>0`$，$`Q=\lfloor\exp(\alpha\sqrt H)\rfloor`$，$`H=\log(4X)`$。$`\mathcal V`$ 由分母至 $`Q`$、半宽 $`2Q/X`$ 的辅助弧组成。沿用 [833](833-height-stepcross.md) 的 $`W=1-K_n`$。固定 $`A\ge1/\log(5/3)`$，令

```math
 \begin{aligned}
 B_*&=(A+1)\exp(4-4/A)-1,\qquad
 R=\frac1{A+1}-\frac1{B_*+1},\\ D&=\frac{A-1}{2A^2}-\frac R4,\qquad F=\frac1{2A}-\frac R8 .
 \end{aligned}
```

两常数均为正。对 $`D`$，用 $`R< 1/(A+1)`$ 和 $`A^2>2`$ 即可。

任取固定 $`0\le b< 8(B_*+1)D\alpha`$。倒密度 $`t_i=1/\kappa_{d_i}`$ 可在 $`[A,B_*+b/\sqrt H]`$ 内任意选取。允许任意有限项，$`w_{ij}\ge0`$ 且总和一。对每个充分大的偶数 $`X\le n< 2X`$ 一致有

```math
 \boxed{\frac1{3XH}\int_{\mathcal V^c} W
 \left|\sum_{ij}w_{ij}Z_iZ_j-Z_0^2\right|
 \ge\frac{D\alpha-b/(8(B_*+1))}{F\sqrt H}-O_{A,b,\alpha}(1/H).} \qquad (1)
```

这里 $`Z_i=\widehat E_{d_i}/\kappa_{d_i}`$，$`Z_0=\widehat P`$。故即使在 $`B=B_*`$，费用也至少与 $`X\sqrt H`$ 同阶。对 [834 式 (1)](834-height-stepcone.md)，还要除以 $`n`$ 和介于 $`1+A^2`$ 与 $`1+(B_*+b/\sqrt H)^2`$ 之间的正数，仍然超出固定预算。

## 2. 辅助弧内共同扣去多少

记 $`d\nu=W\,d\xi/(3XH)`$。下面证明存在 $`\delta`$ 满足

```math
 \begin{gathered}
 \frac{\alpha}{\sqrt H}-O(1/H)\le\delta\le
 \frac{2\alpha}{\sqrt H}+O(1/H),\\ \int_{\mathcal V} Z_i\overline{Z_j}\,d\nu=
 \delta+O(H^{-3/2})\quad(i,j>0),\qquad
 \int_{\mathcal V}|Z_0|^2\,d\nu=\delta .
 \end{gathered} \qquad (2)
```

不要求素数和双因子之间的交叉内积也相同。按 833 第 2 节，归一前即用 $`W\,d\xi`$ 积分时，$`Z_i`$ 可用 $`x+y`$、$`Z_0`$ 可用 $`x-y`$，每个乘积积分付 $`O(X/\sqrt H)`$。这里 $`x,y`$ 分别是普通和可能的实特征主项。$`\int_{\mathcal V}|xy|\ll X/\sqrt H`$。因此两种能量均由 $`|x|^2+|y|^2`$ 给出。取 $`\delta`$ 为 (2) 的素数端积分即可。

先记 $`\mu`$ 为 Möbius 函数。所需的分母和为

```math
 S(Q)=\sum_{q\le Q}\frac{\mu^2(q)}{\varphi(q)}=\log Q+O(1).
```

确实，将系数写成 $`1/j`$ 与乘性函数 $`g`$ 的 Dirichlet 卷积，$`g(p)=1/(p(p-1))`$，$`g(p^2)=-g(p)`$，更高次幂为零。则 $`\sum g=1`$，$`\sum |g(j)|\log(2j)<\infty`$。对内层调和和求和即得。

在 $`|x|^2`$ 上先用权一。每条弧的连续部分 $`I_1(1)`$ 平方积分为 $`3X+O(X/Q)`$，由 Plancherel 和倒数衰减得出。换回 $`W`$，对每一步 $`s=\pm 2^j`$ 先合并分子。因 $`s`$ 无奇素因子，

```math
 \sum_{q\le Q}\frac{\mu^2(q)|c_q(s)|}{\varphi(q)^2}
 \le 2\prod_{p>2}\left(1+\frac1{(p-1)^2}\right).
```

故步平均的改变量为 $`O(X)`$，普通项给 $`3X\log Q+O(X)`$。这已经给出下界。

若有实特征，导子为 $`f\le Q`$，按 833 的 Gauss 和公式，$`|y|^2`$ 在权一下的系数和为

```math
 \frac f{\varphi(f)}
 \sum_{\substack{j\le Q/f\\(j,f)=1}}\frac{\mu^2(j)}{\varphi(j)}
 \le S(Q).
```

展开 $`f/\varphi(f)=\sum_{d\mid f}\mu^2(d)/\varphi(d)`$，每个 $`dj\le Q`$ 的分解由与 $`f`$ 的公因子唯一确定。连续部分由 Plancherel 至多 $`\int_0^{3X}z^{2\beta-2}dz\le3X+O(1)`$，在一以下用 $`\beta\ge7/8`$ 即可。

实特征为本原二次特征，其导子的二部分至多八，因模高次二幂时所有模八余一的单位都是平方。故 $`|c_f(s)|\le 4`$，奇部分与步互素。对 $`W`$ 的修正项，分母 $`fj`$ 的 Ramanujan 和可分开。系数绝对值之和至多为

```math
 \frac{f|c_f(s)|}{\varphi(f)^2}
 \sum_j\frac{\mu^2(j)|c_j(s)|}{\varphi(j)^2}\ll 1.
```

这里用了 $`\varphi(f)\gg\sqrt f`$。所以特征平方至多再贡献 $`3X\log Q+O(X)`$，得到 (2)。

## 3. 临界点的移动

全圆内积如 835 第 4 节。扣去 (2) 后，弧外内积为

```math
 \langle Z_i,Z_j\rangle_{\rm out}
 =\min(t_i-\delta,t_j-\delta)+O(1/H),\qquad
 \|Z_0\|_{\rm out}^2=1-\delta+O(1/H).
```

将 835 的检验用于平移后的初段长度。置 $`u=b/\sqrt H`$，令 $`c`$ 在一附近解

```math
 \frac{A-\delta+c}{2(A-\delta)}
 +\frac18\log\frac{B_*+u-\delta+c}{A-\delta+c}=1 .
```

当 $`\delta=u=0,c=1`$ 时成立，左边对 $`c`$ 的导数是 $`F>0`$。在 $`c=1-\delta`$ 处左边为

```math
 1-D\delta+\frac{u}{8(B_*+1)}+O(\delta^2+u^2).
```

由局部隐函数定理，

```math
 c-(1-\delta)=
 \frac{D\delta-u/(8(B_*+1))}{F}+O(1/H).
```

对任意有限组实际节点，835 第 3 节的折线能量至多为上面的连续值一。其斜率差非负、总和有界，因 $`c`$ 仍为正且 $`A-\delta`$ 与零有固定间隔。在弧外直接用 835 第 4 节的相位，混合部分给出 $`c-O(1/H)`$，扣除素数部分只需 $`1-\delta+O(1/H)`$。代入 (2) 得 (1)。全程没有假设例外实零点不存在。

**核验和下一步。** 纸面结论。Lean 辅助核验共同平移、乘积差、截断范围和临界导数的正性等步骤。实验核了 4,096 个导子参数的上界、102,400 项 Ramanujan 和及 930 组边界变化。下一步检验能否只在更大范围的有理弧上扣掉一小块固定比例的共同能量。要保持每一项的误差小于该比例，并且最终仍在原辅助弧的补集上给出下界。没有估计指定中心的有符号误差。
