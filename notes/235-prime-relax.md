# 235 · 超过平方根的单个同余仍会丢失方向

2026-12-16 · [题面](../README.md) · [Lean](../lean/PrimeRelax.lean)

沿用 [234](234-dual-support.md) 的 $`T,I,t,B_i,c_i`$。把真实行 $`x+y=w`$ 放宽为两端仍在 [232](232-tensor-cost.md) 的 $`\mathcal C_Z`$ 中，并且

```math
 x+y\equiv w\pmod q,\qquad (x,y)\mid w .
```

仍只取非零图案，合并相同行，记此规划的值为 $`U_{w,q}(\sigma)`$。取

```math
 Q=\frac n{T H^8},\qquad Q/\sqrt n\to\infty.
```

对任意固定 $`j`$，在 $`[Q,2Q]`$ 的素数中除去比例趋零的一部分，**同时对所有和数与两个方向**，存在固定 $`c>0`$ 使

```math
 \boxed{U_{w,q}(\sigma)\le -(1+c)^2.} \qquad (1)
```

所以不能用这个放宽规划来证明 234 式 (2)。例如沿 $`n=2^k`$，[004 第 2 节](004-truncation.md) 的平方自由中心除数只有 1 和 2，$`\Delta(n)=o(1)`$，而各偶数的完整奇异级数至少为 $`2\prod_{p>2}(1-1/(p-1)^2)>1`$（放宽到全部整数 $`p\ge3`$ 后乘积为 $`1/2`$）。这没有排除特选的例外模数，也没有给出实际支撑上的反例。

## 1. 分到剩余类上的两列

把 232 的修正符号记为 $`f`$，以免与 234 的 $`t`$ 混淆。$`|f|\le1`$，且 $`\nu(fu_d)=r_n\mathbf1_{d=1}+e_d`$，其中 $`r_n\ge1+2c`$，加权绝对误差小于任意固定 $`h`$ 负幂。这个函数先于 $`q`$ 固定。对 $`g=1,f`$ 以及每个粗 $`d\le T`$，置

```math
 F_d(a)=\nu(g u_d\mathbf1_{x\equiv a\bmod q}),\qquad
 L_d=\nu(g u_d),\quad
 D_d^2=q\sum_{a\bmod q}|F_d(a)-L_d/q|^2 .
```

令 $`\mathbb E_q`$ 表示上述素数上的平均。有

```math
 \mathbb E_q D_d^2\ll
 H^3\left(\frac1{Qd^2}+\frac Q{nd}\right). \qquad (2)
```

确实，由有限 Parseval，$`D_d^2`$ 为非零频率上的 Fourier 和平方之和。写 $`x=dk`$，因 $`q>T`$，乘 $`d`$ 只重排频率。对长度 $`M=\lfloor n/d\rfloor`$ 的多项式 $`P(\theta)=\sum_{k\le M}z_k e^{2\pi i k\theta}`$，在这些既约分数点上有

```math
 \sum_{q}\sum_{a=1}^{q-1}|P(a/q)|^2
 \ll (Q^2+M)\sum_k|z_k|^2.
```

为直接验证，取以各分数为中心、长度 $`1/(4Q^2)`$ 的不交圆周区间。中心值的平方至多为区间平方平均加 $`\int |(|P|^2)'|`$。累加后导数部分由 $`2\|P\|_2\|P'\|_2\le4\pi M\sum|z_k|^2`$ 控制。现在 $`|z_k|\le H/n`$，素数数目 $`\gg Q/H`$，即得 (2)。

由 Cauchy 和粗除数的调和和，

```math
 \mathbb E_q\sum_{d\le T}^{\rm rough}\tau(d)^jD_d
 \ll H^{3/2}v^{O_j(1)}(Q^{-1/2}+\sqrt{QT/n})
 \ll H^{-2}.
```

这里用 $`\sum \tau(d)^j/\sqrt d\le\sqrt T\sum \tau(d)^j/d`$。还可加入一个单独的 $`d=1`$ 测试，$`g`$ 为不含非平凡短除数的指示函数。故除去比例 $`O(1/H)`$ 的模数，上述几项同时至多 $`H^{-1}`$。

## 2. 不必对和数作并集上界

对每个好模数，以独立测度 $`\nu\otimes\nu`$ 为底，赋予每对合数的密度

```math
 q\,\mathbf1_{x+y\equiv w\bmod q}\big(1-\sigma f(x)f(y)\big).
```

它非负。对同一 $`g`$ 的两列，

```math
 \left|q\sum_{a\bmod q}F_d(a)F_e(w-a)-L_d L_e\right|
 \le D_d D_e.
```

减去常数列后用 Cauchy，反射只重排剩余类。这解释了为何同一个好模数可以对所有 $`w`$ 同时使用。乘两侧的除数权并加总，误差至多为上一节加权和的平方。于是由 232 第 2 节及 [233 第 1 节](233-pair-mean.md)，该测度在 $`u_d\otimes u_e`$ 上的质量为

```math
 b_db_e-\sigma r_n^2\mathbf1_{d=e=1}+\mathcal E_{de},\qquad
 \sum_{d,e}\tau(d)^j\tau(e)^j|\mathcal E_{de}|=o(1). \qquad (3)
```

## 3. 去掉不相容的行

可直接只留 $`(x,y)=1`$。在同余条件下，有公共素数 $`p>Z`$ 的行数至多

```math
 \ll\frac{n^2}{qZ}+nH+\frac{n^2}{q^2}.
```

对 $`p\ne q`$，数 $`x`$ 的倍数，再在 $`y/p`$ 上数一个余类，得到 $`n^2/(qp^2)+n/p`$。对 $`p=q`$ 单列。乘 $`qH^2/n^2`$ 后足以吸收任意对数幂。对 (3) 的加权绝对误差可先乘 $`\tau(x)^{j+1}\tau(y)^{j+1}`$ 再用 Cauchy，因为在同余条件下每个 $`x`$ 至多对应 $`O(n/q)`$ 个 $`y`$，反向也成立，普通固定次除数矩只损失对数幂。

剩下的全零行不影响非常数坐标。由 [225 第 1 节](225-thin-pair.md)，单端没有非平凡短除数的合数质量 $`O((\log v)/v)`$。对第 1 节附加的指示函数使用第 2 节的反射界，乘上不超过 2 的符号因子后，全零行总质量仍为 $`o(1)`$。

把每个非零图案的质量合并作 234 式 (3) 的 $`z_r`$。由 (3) 常数坐标给出总质量 $`t-\sigma r_n^2+o(1)`$，其余坐标的惩罚和为 $`o(1)`$。所以对偶值至多 $`-r_n^2+o(1)`$，得 (1)。实际等式只允许一个和数，而这里同一剩余类仍可含 $`O(T H^8)`$ 个和数。下一步检验能否只取少量额外和数就保持这组错误方向的质量。

[PrimeRelax.lean](../lean/PrimeRelax.lean) 按 [009](009-marks.md) 严格通过 6 条有限声明，限标准三公理。含非负性、有限剩余类中心化、加权和平方、两个方向的符号和参数恒等式。大筛与渐近估计为纸面推导，234 式 (2) 的真实支撑版本及原题待证。
