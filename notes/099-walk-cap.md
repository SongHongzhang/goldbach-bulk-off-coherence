# 099 · 把表示数的条件下界提高到 1.275

2026-12-14 · [题面](../README.md) · [步数的组合](093-walk-dual.md) · [有理数核算](../scripts/walk_cap.py) · [Lean](../lean/WalkCap.lean)

若题面下界成立，则对每个充分大的偶数 $`n`$，有

```math
 R_n(n)>M_n(n)-0.0447n,\qquad
 \#\{(p,p')\in P_n^2:p+p'=n\}>\frac{1.275n}{\log^2 n} .
 \qquad (1)
```

$`R_n(n)`$ 计对数加权的有序素数对，$`M_n(n)`$ 是题面主弧系数。[093](093-walk-dual.md) 给出的两个常数是 0.177 和 1.143。改进来自同一组移位平均的两种表示。一种控制总变差，另一种借助 [Zhou 等定理 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=2) 排除一段支撑。

沿用 [092](092-long-walk.md) 的独立步长、落点 $`V_j`$ 及 $`g_j=\mathbb E d_n(V_j)`$。实际上，只需以下 13 个步数的平均下界

```math
 \begin{aligned}
 &\mathbb E[J(V_j)/V_j]\ge-1/1152-10^{-8},\\[3pt]
 &j=0,1,\ldots,9,\ 14,\ 15,\ 31.
 \end{aligned}
 \qquad (2)
```

所有落点都使用其自身的题面参数。以下先证明不需要 (2) 的部分。

## 1. 余弦平均超过 0.885 的集合

记 $`K=K_n`$、$`L=L_n`$、$`H=\log n`$。取

```math
 \kappa=177/200,\quad s=6/5,\quad \lambda=3.439,\quad
 p(x)=1+0.457x+0.04x^2+0.0014x^3 .
```

对 $`|x|\le1`$，有 $`1/2\le p(x)\le3/2`$ 以及

```math
 e^{sx}p(x)+e^{-sx}p(-x)\le\lambda p(2x^2-1).
 \qquad (3)
```

令 $`z=x^2`$。左侧展开为 $`z`$ 的非负幂级数。保留常数、一次和二次项，以 $`z^3`$ 乘剩余系数之和控制其余项。由 $`e^s<3.3202`$、$`e^{-s}<0.3012`$，得到上界

```math
 2+2.6168z+0.496992z^2+0.0363736z^3 .
```

右侧减它等于 $`(153+6367z-5659z^2+2679z^3)/1250000>0`$。

对圆上的均匀变量 $`t`$ 令 $`X_j=\cos(2\pi 2^jt)`$。给定 $`2^{j+1}t\bmod1`$，两个等概率原像给出相反的余弦值，$`X_{j+1}=2X_j^2-1`$。先在积分中插入 $`2p(X_1)\ge1`$，从 $`j=1`$ 起逐次条件平均，用 (3) 得

```math
 \int_0^1 \exp(sLK)\,dt\le3(\lambda/2)^L .
```

由于 $`\lambda^4/2<69.936<\sum_{j=0}^{13}4.248^j/j!<\exp(4s\kappa)`$，有某个固定 $`\delta>0`$ 使

```math
 |\{t:K(t)>\kappa\}|
 \le 3(\lambda e^{-s\kappa}/2)^L
 \ll n^{-3/8-\delta} .
 \qquad (4)
```

这里 $`L=(\log_2 n)/2+O(1)`$。指数中严格超过 $`3/8`$ 的部分很小，但足以吸收下一节的任意小损失。

## 2. 真实误差的另一种表示

取实光滑函数 $`\phi`$，紧支撑在 $`(1/2,2)`$ 内，1 附近恒为 1。用 [096](096-step-recovery.md) 的 $`D(v)=(R_\Lambda(v)-v\mathfrak S(v))/n`$ 定义

```math
 F(t)=\sum_{v\ge1} D(v)\phi(v/n)e(vt),\qquad e(y)=\exp(2\pi\mathrm i y).
```

[095](095-half-arc.md) 的 Main 提供 Dirichlet GRH。由 096 式 (1) 和 Parseval，$`\int|F|^2\ll_\epsilon n^{3/8+\epsilon}`$。故由 (4) 及 Cauchy，取 $`0<\epsilon<\delta`$ 得

```math
 \int_{K>\kappa}|F|\,dt=o(1).
 \qquad (5)
```

还需要不随 $`n`$ 增长的界

```math
 \int_0^1 K^2|F|\,dt\ll1 .
 \qquad (6)
```

对 $`w=\phi`$ 或 $`w(x)=x\phi(x)`$，令 $`H_w(t)=\sum_{v\in\mathbb Z}w(v/n)e(vt)`$。Poisson 求和给出 $`|H_w(t)|\ll n(1+n\|t\|)^{-4}`$，$`\|t\|`$ 是距最近整数的距离。因 $`|(K^2)'|\ll\sqrt n`$，一致有

```math
 \int K(t+u)^2|H_w(u)|\,du\ll K(t)^2+n^{-1/2}.
 \qquad (7)
```

先看 $`R_\Lambda`$ 部分。它等于 $`(\sum_{x\le2n}\Lambda(x)e(xt))^2/n`$ 与 $`H_\phi`$ 的圆卷积。用 (7) 即可调用 092 第 2、3 节的素数差界。具体地，改用 $`2n`$ 的上限，步长仍取 $`L_n`$，非零差按 092 式 (5) 上界求平均，零差的概率为 $`1/(2L_n)`$。高次素数幂及删去的小素数的平方和为 $`O(\sqrt n H^2)`$，由 Parseval 和平方和不等式补回。故 $`K^2`$ 加权能量为 $`O(n)`$。额外的 $`n^{-1/2}`$ 项乘无权能量再除以 $`n`$ 得 $`O(n^{-1/2}H)`$。

再看 $`\mathfrak S`$ 部分。按 [004](004-truncation.md) 展开为常数乘 $`\sum_{d\le n} f(d)\mathbf1_{2d\mid v}`$。对每个奇平方自由 $`d`$，其核是 $`H_{x\phi}`$ 在 $`a/(2d)`$ 上平移后的平均。由 (7) 只需控制

```math
 \frac1{2d}\sum_{a\bmod 2d} K(a/(2d))^2
 =\Pr(2d\mid X-Y)
 \le \frac1{2L}+\frac1{r_d} .
```

此处 $`X,Y`$ 为两个独立步长，$`r_d`$ 为 2 模 $`d`$ 的阶，$`r_1=1`$。不等式即 092 第 3 节的碰撞计数。由 004 的 $`\sum_{d\le n}f(d)\ll H`$、$`\sum_d f(d)/r_d<\infty`$，得到 (6)。

## 3. 把支撑和总变差两个界合在一起

令 $`\sigma_n`$ 为把实符号密度

```math
 -K(t)^2\Re\big(F(t)e(-nt)\big)\,dt
```

按 $`t\mapsto K(t)`$ 推到 $`[-1,1]`$ 的测度。对固定 $`j\ge0`$，

```math
 \int x^j\,d\sigma_n(x)=-\mathbb E D(V_{j+2})=g_{j+2}+o_j(1).
```

第一步对充分大的 $`n`$ 成立，因为落点在 $`\phi=1`$ 处。第二步将 $`R_\Lambda`$ 换成 $`R_n`$，损失 $`O_j(n^{-1/2}H^2)`$，再按 [045 第 3 节](045-bias-criterion.md) 对最后一步平均，$`M_n(V)/n`$ 可用 $`(V/n)\mathfrak S(V)`$ 替换，平均误差趋零。

取 093 式 (3) 的 $`\nu_n`$，其总变差至多 41。由 (6)，$`\sigma_n`$ 总变差也一致有界。两者的每个固定多项式积分之差趋于零，故由一致多项式逼近，对每个固定连续函数也成立。取

```math
 f_j(x)=x^j-\min(x,\kappa)^j .
```

它在 $`x\le\kappa`$ 时为零，故由 (5) 有 $`\int f_j\,d\sigma_n=o_j(1)`$，同样 $`\int f_j\,d\nu_n=o_j(1)`$。将 $`\nu_n`$ 按 $`x\mapsto\min(x,\kappa)`$ 推过去，便得到

```math
 \mathrm{supp}\,\nu'_n\subset[-1/2,177/200],\qquad
 \|\nu'_n\|_{\rm TV}\le41,\qquad
 g_{j+2}=\int x^j\,d\nu'_n(x)+o_j(1).
 \qquad (8)
```

这一步只转移固定连续函数的积分，没有对两个测度的总变差之差作任何假设。

## 4. 从 13 个步数得到 (1)

在 093 式 (4) 中取 [脚本](../scripts/walk_cap.py) 的整数表 `A` 除以 $`10^9`$ 作为 $`P`$ 的系数。其非零次数为 $`0,\ldots,7,12,13,29`$。按 093 第 4 节的方法，这次换元 $`x=(-100+177t)/(200(1+t))`$，以 Bernstein 系数在 61 个子区间上做整数核验，得到

```math
 2+P(1)=46.578036169,\qquad
 \max_{-1/2\le x\le177/200}|1-(1-x)P(x)|\le0.00010245 .
```

由 (2)、092 式 (6) 和 (8)，

```math
 g_0\le46.58(1/1152+10^{-8})+41\cdot0.00010245+o(1)<0.0447
```

对充分大的偶数成立。结合 093 的 $`M_n(n)/n>1.32`$，每对权重至多 $`\log^2 n`$，便得 (1)。若题面成立，所有落点最终都不小于题设起点，因而满足 (2)。

## 5. 核验范围

[WalkCap.lean](../lean/WalkCap.lean) 按 [009](009-marks.md) 的环境严格核验，仅标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.WalkCap.positive | 三次多项式在 $`[-1,1]`$ 上的上下界 |
| BOC.WalkCap.majorant | (3) 中两个多项式的比较 |
| BOC.WalkCap.threshold | 高值集合所用有理常数 |
| BOC.WalkCap.cost | 合并误差的数值余量 |
| BOC.WalkCap.trim | 截去支撑右端时，保留区间内的值不变 |

在仓库根目录运行 `python -B scripts/walk_cap.py`，用有理数核查指数函数界、(3) 的系数、(4) 的严格余量和第 4 节的多项式。脚本复用 `walk_dual.py` 的区间细分。外部均方定理未在本地重编。式 (1)–(8) 的完整推导在纸面层面。仍未证明 (2)，因而没有得到无条件的表示数下界。
