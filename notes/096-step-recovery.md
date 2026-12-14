# 096 · 在许多短等差数列上同时恢复同一个中心

2026-12-14 · [题面](../README.md) · [分母定位](095-half-arc.md) · [Lean](../lean/StepRecovery.lean)

对任意一个预先给定的偶数以及题面用到的全部移位，下面把实际误差同时转成一组 Jacobi 和。每个模数给出一次测量。在几乎所有这些模数上，即使中心恰好是例外点，测得的量也以幂次精度接近同一个数。这提供了检验逐点下界的另一种方式。

## 1. 输入及例外数

令 $`H=\log n`$、$`h=\log H`$，对正整数定义

```math
 R_\Lambda(v)=\sum_{x+y=v,\ x,y\ge1}\Lambda(x)\Lambda(y),\qquad
 D(v)=\frac{R_\Lambda(v)-v\mathfrak S(v)}{n}.
```

奇数处奇异级数为零。用 [Zhou、Zou、Yang、Miao 和 Yang 的定理 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=2)。该文在本原 Dirichlet GRH 下给出区间 $`(X,2X]`$ 上未归一化误差平方和 $`O_\epsilon(X^{19/8+\epsilon})`$，对任意 $`\epsilon>0`$ 成立。参见[作者的 Lean 终点](https://github.com/czynb666/goldbach-19-8/blob/af617a84fae60f3c40e6e54e99ffe2a9232678f4/lean/Goldbach19.lean) 中的 `CombinedAudit.paper_bounds_of_grh` 及[零点前提](https://github.com/czynb666/goldbach-19-8/blob/af617a84fae60f3c40e6e54e99ffe2a9232678f4/lean/Goldbach19/DampedArc.lean)。此处 GRH 用 [095](095-half-arc.md) 的 Main 提供。以有限个区间覆盖，得

```math
 \sum_{n/2\le v\le3n}|D(v)|^2\ll_\epsilon n^{3/8+\epsilon}.
 \qquad (1)
```

下文指数中 $`o(1)`$ 表示允许任意小正损失。沿用 [094](094-joint-density.md) 的中心减移位算子 $`\mathcal D_m`$。对偶数 $`n\le m\le2n`$ 有

```math
 \frac{J(m)}m=\Delta(m)+\frac nm\mathcal D_m D+O(1/h),
 \qquad \Delta(m)=\mathfrak S(m)-M_m(m)/m\ge-o(1).
 \qquad (2)
```

由 [004](004-truncation.md)、[045 第 3 节](045-bias-criterion.md) 和 094 的全圆换权得到，补上高次素数幂只需归一化误差 $`O(n^{-1/2}H^2)`$。将 $`m`$ 按两个可能的 $`L_m`$ 分组。每组固定一次平移是单射，故平移平均的平方和由 Jensen 及 (1) 控制。于是 $`\mathcal D_m D`$ 的平方和也满足 (1) 的界。对足够大的 $`n`$，实际违反下界就要求 $`\mathcal D_m D<-1/2304`$，故

```math
 \#\{m\in[n,2n]:2\mid m,\ J(m)/m<-1/1152\}
 \ll_\epsilon n^{3/8+\epsilon}.
 \qquad (3)
```

这里只用到论文的均方定理。仅知道无素数表示的偶数个数，无法推导 (3)。

## 2. 对指定中心的恢复公式

固定实光滑函数 $`W`$，支撑在 $`[-1,1]`$，满足 $`W(0)=1`$、$`\int_{\mathbb R}W=0`$。例如取在零附近为 1 的光滑截断 $`\psi`$，令 $`W(x)=(x\psi(x))'`$。取

```math
 Q=n^{9/20},\qquad T=n^{1/20}.
```

令 $`v`$ 为 $`[3n/4,9n/4]`$ 内任意偶数。以 $`\mathbb E_q`$ 表示对 $`Q< q\le2Q`$ 且 $`q\nmid v`$ 的素数均匀取平均。对模 $`q`$ 单位 $`x,y`$ 定义

```math
 \begin{aligned}
 K_{q,v}(x,y)
 &=\mathbf1_{x+y=v}
 -\frac{3-\mathbf1_{x=v}-\mathbf1_{y=v}-\mathbf1_{x+y=0}}{q-1}
 +\frac{2(q-2)}{(q-1)^2},\\[3pt]
 B_q(v)&=\frac1n\sum_{\substack{x,y\ge1\\q\nmid xy}}
 \Lambda(x)\Lambda(y)W\left(\frac{x+y-v}{qT}\right) K_{q,v}(x,y).
 \end{aligned}
```

指标函数内等式按模 $`q`$ 理解。纸面结论为

```math
 \mathbb E_q |B_q(v)-D(v)|^2\ll n^{-1/40+o(1)} .
 \qquad (4)
```

先证明恢复公式中的算术误差部分。对每个 $`q`$，数列 $`v+tq`$ 中 $`t=0`$ 的系数恰为 1。对 $`0<|t|\le T`$，所有 $`(q,t)`$ 给出互异的整数。因为若 $`tq=t'q'`$ 而素数不同，就有 $`q\mid t'`$，与 $`0<|t'|< q`$ 矛盾。因此用 Cauchy、(1) 及素数定理得到

```math
 \mathbb E_q\left|\sum_t W(t/T)D(v+tq)-D(v)\right|^2
 \ll \frac{TH}Q n^{3/8+o(1)}=n^{-1/40+o(1)}.
 \qquad (5)
```

式 (5) 允许中心是整段中误差最大的点。还需核实两件事，分别是数列中的奇异级数可以删掉，以及 $`K_{q,v}`$ 的修正项确实足够小。

## 3. 短数列上的奇异级数

证明

```math
 \mathbb E_q\left|\sum_t W(t/T)\mathfrak S(v+tq)\right|^2
 \ll n^{-1/40+o(1)}.
 \qquad (6)
```

换成带系数 $`(v+tq)/n`$ 的和也成立，因 $`\mathfrak S\ll h`$，单次替换 $`(v+tq)/n`$ 为 $`v/n`$ 的总误差为 $`O(T^2 Qh/n)`$。以下只需处理偶数位移 $`t=2r`$。用 004 的展开，除去固定的正因子后，待估计的和为

```math
 \sum_d f(d)F_d(q),\qquad
 f(d)=\prod_{p\mid d}\frac1{p-2},\qquad
 F_d(q)=\sum_{d\mid v+2rq}W(2r/T).
```

这里 $`d`$ 遍历奇平方自由数，最后的和对整数 $`r`$。利用 $`f(d)\le n^{o(1)}/d`$ 和约数个数界，$`d>T^2`$ 的总贡献逐个 $`q`$ 为 $`O(T^{-1}n^{o(1)})`$。对 $`d\le D_0=\sqrt T`$，$`r`$ 在一个模 $`d`$ 的余类中。Poisson 求和的零频为零，非零频由光滑性任意省幂。

余下 $`D_0< d\le T^2`$，写 $`g=(d,v),\,e=d/g`$。则 $`r=gs`$，且

```math
 2s q\equiv-v/g\pmod e .
```

展开平方。对于一对 $`d_1,d_2`$，先把 $`q`$ 换成模 $`l=\mathrm{lcm}(e_1,e_2)`$ 的均匀单位。这个替换的总误差是 $`O(T^2 Q^{-1/2}n^{o(1)})`$。确实，固定 $`r_1,r_2`$ 后两个条件至多指定一个单位类。因 $`l\le T^4\le\sqrt{Q/3}`$，095 式 (3) 在 $`u=0`$ 处对 $`Q\le X\le2Q`$ 的截点适用，取尺度 $`\lfloor X/3\rfloor`$，补最多两项。用特征正交、删高次幂和分部求和，素数落入指定类的比例为 $`1/\varphi(l)+O(Q^{-1/2}H^3)`$，删去整除 $`v`$ 的有限个大素数仍成立。再用 $`\sum f(d)\le n^{o(1)}`$，此处只对中段求和。

置 $`c=(e_1,e_2)`$。在这个均匀模型中，给定 $`q\bmod c`$ 后，两端的剩余坐标独立。固定其中一端，$`s`$ 必须落在一个模 $`c`$ 的单位类，并与 $`e/c`$ 互素。合格项的条件概率为 $`\varphi(c)/\varphi(e)`$。对互素条件容斥，每个新数列上的权和均为 $`O_W(1)`$，因为积分为零而变差有界。故

```math
 |\mathbb E(F_d\mid q\bmod c)|\ll n^{o(1)}c/e .
```

写 $`e_i=c b_i`$。使用条件独立，对 $`b_i>D_0/(g_i c)`$ 求和，利用 $`\sum_{b>x}b^{-2}\ll\min(1,1/x)`$，得到中段的均匀模型贡献至多

```math
 n^{o(1)}\sum_{g_1,g_2\mid v}\sum_{c\ge1}
 \frac{\min(1,g_1c/D_0)\min(1,g_2c/D_0)}{g_1g_2 c^2}
 \ll n^{o(1)}/D_0 .
```

最后一步把每个 $`\min(1,g_i c/D_0)/g_i`$ 控制为 $`\min(1,c/D_0)`$，再在 $`D_0`$ 分段。这就证明了 (6)。

## 4. 三种特征配对恰可扣除

从 (5) 和 (6) 得 (4) 的初步版本，核为 $`\mathbf1_{x+y=v}`$。删掉 $`q\mid xy`$ 的项只损失 $`O(TH^2/n)`$，因为被 $`q`$ 整除且有权的输入只能是 $`q`$ 的幂，只有有界多个。对 $`x=v`$、$`y=v`$ 和 $`x+y=0`$ 三个同余修正，每项连同分母 $`q-1`$ 代价均为 $`O(TH^2/q)`$。例如第一项有 $`O(n/q)`$ 个 $`x`$，每个有 $`O(qT)`$ 个 $`y`$。

常数修正的系数是 $`O(1/q)`$。先补回其中的非单位输入，损失仍为 $`O(TH^2/n)`$。令 $`Y=qT`$，需估计

```math
 \frac1q\sum_u W((u-v)/Y)
 \left(D(u)+\frac un\mathfrak S(u)\right).
```

第一项由 (1) 和 Cauchy 至多 $`n^{o(1)}\sqrt{Y n^{3/8}}/q=n^{-1/80+o(1)}`$。第二项把 $`u/n`$ 换成 $`v/n`$ 花费 $`O(Y^2h/(qn))`$。对奇异级数再用第 3 节的展开。$`d\le\sqrt Y`$ 时按模 $`2d`$ 的零类求和，积分为零故每条数列贡献有界。较大 $`d`$ 时用项数 $`O(Y/d+1)`$，合计除以 $`q`$ 后至多为 $`n^{o(1)}\sqrt Y/q`$。所有新增误差的平方都在 (4) 内。

最后说明核的意义。在两个单位群的乘积上，把原指标分别对第一坐标、第二坐标、两坐标同时乘同一单位这三个作用取平均。这三个投影依次保留 $`\chi=1`$、$`\psi=1`$、$`\chi\psi=1`$ 的配对，每两个投影的乘积都是全平均。各自的平均值依次为

```math
 \frac{1-\mathbf1_{y=v}}{q-1},\quad
 \frac{1-\mathbf1_{x=v}}{q-1},\quad
 \frac{1-\mathbf1_{x+y=0}}{q-1}.
```

全平均为 $`(q-2)/(q-1)^2`$。因此 $`K_{q,v}`$ 恰为三个投影的补投影之积作用在原指标上。只剩 $`\chi,\psi,\chi\psi`$ 均非平凡的项。在基 $`\chi(x)\psi(y)`$ 中，系数为

```math
 \frac{\overline{\chi\psi}(v)}{(q-1)^2}
 \sum_{a\bmod q}\overline{\chi(a)}\,\overline{\psi(1-a)} .
```

## 5. 回到单步下界

给定 $`m`$，在同一组素数中删去整除中心或任一移位的 $`O(H)`$ 个素数。对每个 $`v=m,m\pm2^j`$，限制平均到剩余集合至多放大 (4) 右边两倍。故对每个固定 $`0<\eta<1/80`$，除比例 $`O(n^{-1/40+2\eta+o(1)})`$ 外，所有这些 $`v`$ 同时满足 $`|B_q(v)-D(v)|\le n^{-\eta}`$。对任一这样的模数，

```math
 J(m)/m=\Delta(m)+(n/m)\mathcal D_m B_q+O(1/h).
```

所以指定中心若实际违反下界，则在几乎所有这些素数模数上都有 $`\mathcal D_m B_q<-1/2304`$。这里先指定中心，允许排除的素数随中心变化。还没有排除所有这些模数同时给出负偏差的可能。

## 6. 核验范围

[StepRecovery.lean](../lean/StepRecovery.lean) 按 [009](009-marks.md) 的 Lean 4.36.0 和 Mathlib 严格核验，仅标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.StepRecovery.unique | 带正负号的非零短倍数唯一确定素数和乘子 |
| BOC.StepRecovery.row | 模长至多 1 的权的有限行平方上界 |
| BOC.StepRecovery.recover | 对任意整数中心及任意有限输出集，将所有非中心行平方和控制为乘子数乘总平方和 |
| BOC.StepRecovery.exponents | 两个均方估计的指数核算 |

应用 recover 时可先除以 $`\max(1,\|W\|_\infty)`$。文献均方定理作为外部数学输入使用，核对了陈述，未在本地重编该项目。式 (1)–(6) 的整体推导和 Jacobi 和的识别仍在纸面层面。原命题未证。
