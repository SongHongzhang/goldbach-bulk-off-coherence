# 025 · 从两端各提出一个大素数

2026-12-14 · [题面](../README.md) · [前一篇](024-collapse.md) · [Lean](../lean/TwoMarks.lean)

[024](024-collapse.md) 去掉了两道平方根截点，但取 $`t=0`$ 只会自动删掉 $`z=1`$。这里改用 $`z=de`$ 的唯一拆分，消去两个短除数和。结果让每一端都出现一个大素数，且两端都必须是合数，剩余的符号只涉及去掉两个指定素数后的乘积。

## 1. 结果

沿用 024 的 $`R_I(m)`$、$`\mathfrak S(m)`$，$`H=\log m`$。固定

```math
37/38<\kappa<1,\qquad
\alpha,\beta>0,\qquad \alpha+\beta<\kappa-37/38 .
```

对正整数 $`N`$、实数 $`T`$ 定义

```math
C(N,T)=\sum_{\substack{w\mid N\\ w\le T}}\mu(N/w).
```

纸面结论为，对每个充分大的偶数 $`m`$，任意区间 $`I\subset(0,m)`$，每个固定 $`A>0`$，有

```math
\boxed{\begin{aligned}
R_I(m)-|I|\mathfrak S(m)
&=\sum_{\substack{p>m^\alpha,\ q>m^\beta\\ pq\le m^\kappa}}
  (\log p)(\log q)
  \sum_{\substack{pu+qv=m,\ pu\in I\\ (pu,qv)=1\\ u,v>1}}
  C\left(uv,\frac{m^\kappa}{pq}\right)
  +O(mH^{-A}).
\end{aligned}}
\qquad (1)
```

$`p,q`$ 为素数，$`u,v`$ 为正整数。参数可取 $`\kappa=0.999,\ \alpha=\beta=0.012`$。还可加上 $`pu,qv\ge m^{1-\delta}`$，其中 $`0<\delta<1-\kappa`$ 固定。于是

```math
u\ge m^{1-\delta-\kappa+\beta},\qquad
v\ge m^{1-\delta-\kappa+\alpha}.
```

例如 $`pq>m^\kappa/2`$ 时只剩 $`\mu(uv)`$。这里并未要求任意一对固定素数上有消去。

## 2. 可以消去的短除数和

令 $`x=ad,\ y=be`$，定义

```math
\mathcal B(f,g)=
\sum_{\substack{x+y=m,\ x\in I\\ (x,y)=1}}
\ \sum_{\substack{ad=x,\ be=y\\ de\le m^\kappa}}
 \mu(a)\mu(b) f(d)g(e).
```

取任意两列实系数，分别支撑在 $`k\le m^\alpha,\ l\le m^\beta`$，满足 $`|A_k|\le H^J\tau(k)^J`$、$`|B_l|\le H^J\tau(l)^J`$，$`J`$ 固定。令

```math
F(d)=\sum_{k\mid d} A_k,\qquad G(e)=\sum_{l\mid e} B_l.
```

有

```math
\begin{aligned}
\mathcal B(F,G),\quad \mathcal B(F,\log),\quad
\mathcal B(\log,G)&\ll mH^{-A},\\[3pt]
\mathcal B(\log,\log)&=R_I(m)-|I|\mathfrak S(m)+O(mH^{-A}).
\end{aligned}
\qquad (2)
```

这里第一行分别对三项取绝对值。允许 $`A_k,B_l`$ 依赖 $`m,I`$。证明需要分离两列，不能直接换成任意的 $`A_{k,l}`$。

去掉 $`de`$ 截点时，两端可逐点计算。用狄利克雷卷积 $`\star`$，有 $`\mu\star F=A`$、$`\mu\star G=B`$ 和 $`\mu\star\log=\Lambda`$。前两者支撑很短，第三个仅需扣除高次素数幂与至多一个非互素素数对。因而无截点的四项分别等于零、零、零、$`R_I(m)`$，误差为 $`O(m^{1/2+o(1)})`$。下面只计算 $`de>m^\kappa`$ 的部分。

## 3. 按实际模数选择分界

取 $`0<\epsilon<1/100`$ 使

```math
\kappa'=\kappa-\alpha-\beta-2\epsilon>37/38,\qquad
U=m^{1/2-\epsilon}.
```

如 [024 第 3 节](024-collapse.md)，先限 $`x,y\ge m/H^K`$。各点总绝对权由 $`H,\tau(x),\tau(y)`$ 的固定次幂控制，故 $`K`$ 取足够大即可。对 $`F,G`$ 分别打开 $`k\mid d,l\mid e`$。对没有短除数和的一端，把相应指标固定为 1，系数取 1，保留该端的对数。此时考察的两个模数是

```math
D=ak,\qquad Q=bl .
```

### 两个模数均不超过 U

此时 $`ab\le U^2`$，故 $`de>m^\kappa`$。互素要求 $`(DQ,m)=(D,Q)=1`$，固定两模数后的密度为 $`\varphi(m)/(mDQ)`$，取整及分部求和的总误差为 $`U^2m^{o(1)}`$，因为同一模数的拆法数不超过其约数个数。

只要左端选了 $`F`$，在密度中固定 $`k,l,b`$，先求 $`a`$。若 $`(k,Qm)>1`$ 或 $`(Q,m)>1`$，贡献为零。否则内和含有

```math
\sum_{\substack{a\le U/k\\ (a,Qm)=1}}\frac{\mu(a)}a
\ll_N H^{-N},
```

由 [016 式 (5)](016-paired.md) 的两参数相减得到，因为 $`U/k>m^{1/5}`$，$`Qm\le m^2`$。剩余的 $`1/(kbl)`$ 连同各权求和只损失对数幂。右端选了 $`G`$ 时可先求 $`b`$。两端都是对数时，展开 $`(\log x-\log a)(\log y-\log b)`$，按 024 第 3 节处理，只有 $`\log a\log b`$ 项给出 $`\mathfrak S(m)`$。

### 两个模数均超过 U

容斥指标 $`c\mid m,\ c\mid x`$ 如 024 第 4 节截到 $`m^\epsilon`$，预先加上 $`(DQ,m)=1`$。此时

```math
DQ< m^{2-\kappa+\alpha+\beta},\quad
cDQ\le m^{2-\kappa'},\quad
\max(cD,Q)\le m^{3/2-\kappa'}.
```

按 $`a,b`$ 分格，在每格内按 $`cD,Q`$ 分别合并系数。$`D>U,Q>U`$ 都是单列限制，可以在合并前施加。只保留在 $`a,b`$ 上可能满足 $`ab< m^{2-\kappa}`$ 的格，格的最大乘积只多一个有界因子。由 [023 式 (6)](023-hyperbola.md) 用参数 $`\kappa'`$，取整误差有幂次节省。注意并没有在使用取整估计之后再乘以 $`m^{\alpha+\beta}`$。

分格边界沿用 024 的抛物线带宽。把每格系数分别换成绝对值也可以用同一取整估计，密度绝对和由 $`\sum |A_kB_l|/(cabkl)`$ 乘固定对数幂控制。恢复精确截点后，固定 $`b,k,l,c,x`$，在 $`a>U/k`$ 的区间上应用同一零次矩估计和分部求和。上限至多 $`m^{3/2-\kappa+\alpha+\beta+\epsilon}<m^{3/4}`$，所以全区可略。

### 只有一个模数大

设 $`D>U,\ Q\le U`$。用 $`d=x/a`$ 代替 $`a`$。此时关键的两个不等式为

```math
d/k< x/U,\qquad dy>m^\kappa b .
```

按 $`d/k,d,b`$ 各分成公比 $`1+\rho`$ 的格，$`\rho=H^{-F_0}`$。这只需固定对数幂个格，左边两个指标之间的约束放在同一列。用下端点换出每格共用的区间。第一处边界所涉的点满足 $`|x-Uj|\ll\rho m,\ j=d/k\mid x`$，对 $`j\le m/U`$ 数倍数即可。第二处边界仍有 $`b\le U,\ d\ll H^K m^{\kappa-1}b`$。两处涉及的不同整数点总数至多

```math
O\left(\rho mH^3+m/U+H^K m^{\kappa-2\epsilon}+U\right)
```

如 024 第 5 节。再用 Cauchy 和固定阶除数矩处理全部重数，选 $`F_0`$ 足够大。

使用 $`\mu(a)=\lambda(x)\lambda(d)\mu^2(x/d)`$，照 024 截取 $`r^2\mid x/d,\ r\le H^{J_0}`$ 和 $`c\mid (x,m),\ c\le m^\epsilon`$。对保留的格，左端合并到最小公倍数

```math
[dr^2,c]\ll m^{1/2+\epsilon+\alpha}H^{2J_0}m^\epsilon
\le m\exp(-H^{1/2}).
```

这里用 $`d/k\le (1+\rho)m/U`$。因 $`k\mid d`$，合并后拆法数仍只损失模数的约数函数的固定次幂。右端合并到 $`bl\le U`$，如果有 $`\log e=\log y-\log b`$ 则对 $`\log y`$ 作分部求和。两列可以直接应用 [014 第 2 节](014-parity.md) 的单侧定理。另一种排列交换两端，反射区间。这就证明了 (2)。

## 4. 大素数与剩余的符号

分别取 $`A_k=\Lambda(k)\mathbf1_{k\le m^\alpha}`$、$`B_l=\Lambda(l)\mathbf1_{l\le m^\beta}`$。用 (2) 把两个对数换成

```math
\log d-F(d)=\sum_{\substack{k\mid d\\ k>m^\alpha}}\Lambda(k),
\qquad
\log e-G(e)=\sum_{\substack{l\mid e\\ l>m^\beta}}\Lambda(l).
```

可同时去掉素数的高次幂。事实上在 $`(V,2V]`$ 内高次素数幂的个数至多 $`O(\sqrt V H)`$，它们的倍数在 $`[1,m]`$ 内至多 $`O(mH/\sqrt V)`$ 个。二进求和从 $`V=m^\alpha`$ 或 $`m^\beta`$ 开始，乘以每点 $`m^{o(1)}`$ 的权后仍有幂次节省。

标记 $`p\mid d,\ q\mid e`$，写 $`d=pi,\ e=qj`$，$`u=x/p,\ v=y/q`$。对给定标记，$`i\mid u,\ j\mid v`$。由 $`(u,v)=1`$，$`w=ij`$ 遍历 $`uv`$ 的除数各一次，$`\mu(a)\mu(b)=\mu(uv/w)`$，截点恰为 $`w\le m^\kappa/(pq)`$。这给出 (1) 的内核。对 $`pu<m^{1-\delta}`$ 或 $`qv<m^{1-\delta}`$ 的项直接用约数界即可，删去后 $`u,v`$ 满足第 1 节所述下界。补回其中 $`u,v>1`$ 的项不改变误差级别。

在上述较长两端上，若 $`u,v`$ 都是素数，每个标记都贡献正值。因为 $`u/(m^\kappa/(pq))=xq/m^\kappa>1`$，$`v`$ 同理，故只有 $`w=1`$，此时 $`\mu(uv)=1`$。高层则可带负号。例如 $`T<2`$ 且 $`T\ge1`$、$`uv`$ 为三种不同素数的乘积时 $`C(uv,T)=-1`$。这只说明核的符号，尚未控制这些层的总量。

## 5. 核验与缺口

[TwoMarks.lean](../lean/TwoMarks.lean) 在 Lean 4.36.0、同 [009](009-marks.md) 的 Mathlib 中严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/TwoMarks.lean
```

| 定理 | 已核验内容 |
| --- | --- |
| BOC.TwoMarks.invert | 对一般算术函数的除数和作莫比乌斯反演 |
| BOC.TwoMarks.tail | 从对数中减去短冯·曼戈尔特和 |
| BOC.TwoMarks.extract | 在除数和中先抽取标记，再遍历商的除数 |
| BOC.TwoMarks.budget | 两个模数都大时引入标记和容斥的指数预算 |

(1)、(2) 与分区误差均为纸面推导。把 (1) 代入 [024 第 6 节](024-collapse.md) 仍需对中心与二次幂移位的差给出下界。下一步对允许的 $`\kappa`$ 平滑平均，在每一对指定素数内先求带符号的除数和，再估计绝对值。
