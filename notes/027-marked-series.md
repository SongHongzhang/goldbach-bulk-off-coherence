# 027 · 两个标记的层数生成函数

2026-12-14 · [题面](../README.md) · [前一篇](026-box-average.md) · [Lean](../lean/MarkSeries.lean)

把 [026](026-box-average.md) 的平滑权放入 [019](019-shapes.md) 的形状模型，能否排除完全反相关？计算结果是**不能**。模型没有素数对时，平滑权恰好给出归一化偏差 $`-1`$。下面按两侧余因子的个数分别求生成函数。它还给出两个带奇偶符号的一次矩，随截点的分布而变化。

## 1. 选出标记后剩下一个单纯形

一侧形状有 $`k`$ 个正坐标，总和为 1，测度为

```math
d\nu_k=\frac{dv_1\cdots dv_{k-1}}{k!\,v_1\cdots v_k},
\qquad \nu=\sum_{k\ge1}\nu_k,\qquad \varepsilon=(-1)^k .
```

第一层质量为 1。两侧取 $`dM_\theta=(1+\theta\varepsilon\varepsilon')\,d\nu\,d\nu'`$，$`-1\le\theta\le1`$。这是连续模型，未假设整数的联合分布等于它。

设 $`\alpha,\beta>0`$，$`\alpha+\beta<\kappa_0<\kappa_1<1`$，$`\kappa`$ 的概率密度光滑，支撑在 $`[\kappa_0,\kappa_1]`$。写

```math
F(w)=\Pr(\kappa\ge w),\qquad
A=1-\alpha,\quad B=1-\beta,\qquad f(u,v)=F(2-u-v).
```

两侧各选一个标记，要求其坐标分别大于 $`\alpha,\beta`$。乘上两标记坐标的积。对余下坐标各取一个子集，令 $`u,v`$ 为两侧**未收入除数**的坐标总和。权为 $`f(u,v)`$ 乘以 $`(-1)`$ 的未收入个数次方。把所有选择相加，所得记为 $`K`$。与 026 一样，两侧均须至少留一个余因子。若一侧没有余因子，函数值本来就为零。

左侧有 $`n+1`$ 个坐标。把被标记的坐标取作依赖坐标，标记权消去其分母，$`n+1`$ 种选择把阶乘变成 $`n!`$。设 $`T_t g(u)=g(u+t)`$，引入算子

```math
D_{A,z}g=\sum_{n\ge0}\frac{z^n}{n!}
\int_{\substack{t_i>0\\\sum t_i< A}}
\left[\prod_{i=1}^n(1-T_{t_i})g\right] (0)
\prod_{i=1}^n\frac{dt_i}{t_i}.
```

第零项为 $`g(0)`$。于是相对于乘积测度的生成函数为

```math
G(z,w)=\int z^n w^r K\,d\nu\,d\nu'
=D_{A,z}^{(u)}D_{B,w}^{(v)} f ,
\qquad (1)
```

其中 $`r+1`$ 是右侧坐标个数。两侧第零项在 (1) 中都不贡献。

### 绝对收敛

把长方形上的光滑函数作光滑紧支撑延拓。对 $`e^{i\xi u}`$ 用 $`|1-e^{i\xi t}|\le\min(2,|\xi|t)`$。放宽单纯形到立方体，按层求绝对值之和至多为

```math
\exp\left(|z|\int_0^A\min(2,|\xi|t)\frac{dt}{t}\right)
\le e^{2|z|}(1+|\xi|)^{2|z|}.
```

两侧相乘后可对傅里叶变换的绝对值积分。因此 (1) 在每个紧集上绝对一致收敛，给出二元整函数。这里保留每个标记内的差分。

026 中有限个均匀变量的卷积只有有限阶光滑性。取无穷和即可得到这里的光滑密度。确实，任取 $`d`$，前 $`d+2`$ 个区间密度的卷积已有连续的 $`d`$ 阶导数，剩余尾和一致趋零，平移后取期望给出 $`C^d`$ 收敛。对任一给定的参数紧集，只需固定足够大的 $`d`$ 即可在傅里叶估计中通过极限。对固定的有限个区间不主张整函数结论。

## 2. 对指数参数求导

写 $`H_z(A,s)=D_{A,z}(e^{su})`$。每个坐标贡献 $`1-e^{st}`$，除以 $`t`$ 后局部一致有界。故可对复数 $`s`$ 逐项求导。任选一个被求导的坐标，导数约掉它的分母，其余坐标的预算减去该坐标，就有

```math
\partial_s H_z(A,s)=-z\int_0^A e^{st}H_z(A-t,s)\,dt,\qquad H_z(A,0)=1 .
```

按比例缩放可知它只依赖 $`As`$。把 $`H_z(A,s)`$ 展开为 $`\sum_{j\ge0} c_j(z)(As)^j/j!`$。用 $`\int_0^A t^{j-i}(A-t)^i\,dt=A^{j+1}(j-i)!i!/(j+1)!`$ 比较系数，得

```math
(j+1)c_{j+1}=-z\sum_{i=0}^j c_i,\qquad
(j+1)c_{j+1}=(j-z)c_j,\qquad c_0=1.
```

把第一个递推在相邻下标处相减，就得到第二个递推。因此

```math
\boxed{H_z(A,s)=\sum_{j\ge0}
   \left(\prod_{i=0}^{j-1}(i-z)\right)\frac{(As)^j}{(j!)^2}.}
\qquad (2)
```

若改用实际收入的坐标和作指数测试 $`e^{-s(1-u)}`$ 且删去第零层，结果是 $`e^{-s}(H_z(A,s)-1)`$。

## 3. 整数参数只读端点

在 $`z=1`$ 和 $`-1`$ 时，(2) 分别给 $`1-As`$ 和 $`e^{As}`$。用第 1 节的傅里叶反演可知

```math
D_{A,1}g=g(0)-Ag'(0),\qquad D_{A,-1}g=g(A).
```

函数 $`f`$ 在两条坐标轴附近为零，在 $`(A,B)`$ 附近恒为 1。故 $`G(1,1)=0`$，$`G(-1,-1)=1`$。每侧的层数比余因子个数多 1，这两个负号恰好相消。于是

```math
\boxed{\int K\,dM_\theta=G(1,1)+\theta G(-1,-1)=\theta .}
\qquad (3)
```

模型的素数对质量为 $`1+\theta`$。特别地，$`\theta=-1`$ 时 (3) 与 026 式 (1) 所需的归一化偏差完全一致。

更一般地，若 $`z`$ 是非负整数，(2) 截为多项式，算子只读 $`0`$ 处的有限阶导数。若 $`z=-l`$ 且 $`l`$ 是正整数，则

```math
c_j(-l)=\binom{j+l-1}{l-1}.
```

这是 $`j`$ 的 $`l-1`$ 次多项式，常数项为 1。按下降阶乘展开，每一项 $`j(j-1)\cdots(j-d+1)`$ 对应 $`(As)^d e^{As}`$，所以算子只读 $`A`$ 处的有限阶导数，函数值的系数为 1。得到整个整数格上的取值

```math
G(a,b)=\mathbf1_{a<0}\mathbf1_{b<0}\qquad(a,b\in\mathbb Z).
\qquad (4)
```

这些取值只断言**模型内**的带权和。给真实整数权再乘层数的幂或指数，026 的等式不保证继续成立。

## 4. 负整数旁边的一次矩

对实数 $`-1<z<0`$，设 $`Y_z`$ 在 $`(0,1)`$ 上的密度正比于 $`y^{-z-1}(1-y)^z`$。分部积分 $`y^{j-z}(1-y)^{z+1}`$ 的导数，得 $`\mathbb E Y_z^{j+1}=(j-z)\mathbb E Y_z^j/(j+1)`$。由 (2) 和傅里叶反演，

```math
D_{A,z}g=\mathbb E g(AY_z).
```

这也给出 (1) 在 $`-1<z,w<0`$ 时的正积分公式，两变量独立取样即可。取 $`z=-1+\delta`$，减去 $`g(A)`$ 后除以 $`\delta`$，令 $`\delta\downarrow0`$，有

```math
\left.\frac{d}{dz}D_{A,z}g\right|_{z=-1}
=\int_0^A\frac{g(u)-g(A)}{A-u}\,du.
```

分母归一化用到 $`\delta\int_0^1 y^{-\delta}(1-y)^{\delta-1}dy\to1`$。减去将 $`y^{-\delta}`$ 换成 1 后的积分，差在 $`y<1/2`$ 一致有界，在另一半用 $`|y^{-\delta}-1|\ll1-y`$。分子则由 $`|g(Ay)-g(A)|\ll1-y`$ 支配。

现在固定第二参数为 $`-1`$，有 $`g(u)=F(1+\beta-u)`$。给定 $`\kappa`$ 时，只在 $`u<1+\beta-\kappa`$ 扣去 1，该分界严格在 $`(0,A)`$ 内。积分后得

```math
\boxed{\begin{aligned}
\int n(-1)^{n+r} K\,d\nu\,d\nu'
&=-\partial_zG(-1,-1)
=\mathbb E\log\frac{1-\alpha}{\kappa-\alpha-\beta},\\[3pt]
\int r(-1)^{n+r} K\,d\nu\,d\nu'
&=-\partial_wG(-1,-1)
=\mathbb E\log\frac{1-\beta}{\kappa-\alpha-\beta}.
\end{aligned}}
\qquad (5)
```

两式相减消去截点分布。相比只代入 $`\pm1`$ 的结果，这给出可以与不同截点、不同标记阈值对照的预测。没有用它估计整数和。

## 5. 核验与下一步

[MarkSeries.lean](../lean/MarkSeries.lean) 用 Lean 4.36.0、同 [009](009-marks.md) 的 Mathlib 严格通过，只依赖标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/MarkSeries.lean
```

| 定理 | 已核验范围 |
| --- | --- |
| BOC.MarkSeries.unique | 满足积分所得求和递推的复系数由短递推唯一确定 |
| BOC.MarkSeries.pochhammer | 短递推化成 (2) 中的有限乘积 |
| BOC.MarkSeries.negativeOne | 负一处的全部系数 |
| BOC.MarkSeries.first、BOC.MarkSeries.positiveOne | 正一处的一阶系数与高阶消失 |
| BOC.MarkSeries.truncate | 非负整数参数的截断 |
| BOC.MarkSeries.parity | 两侧多出的两个标记对奇偶符号的影响 |

单纯形积分、解析延拓所需的收敛性、(1)–(5) 是纸面推导。原题未证。下一步回到整数，检查能否在带标记的等式中保留额外的整除条件，并分辨这种条件能否产生模型以外的约束。
