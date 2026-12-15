# 232 · 用重组修正刘维尔符号，再取张量积

2026-12-16 · [题面](../README.md) · [Lean](../lean/TensorCost.lean)

[231](231-parity-cost.md) 的重组给出一个与短除数系数无关的测试函数。把它加到刘维尔符号上，测试函数仍可逐点限于 $`[-1,1]`$，对常数系数的响应却超过 1。取两个副本可得到**不限制系数矩阵秩**的障碍。

用 [217](217-ternary-pair.md) 和 [228](228-split-depth.md) 的参数。筛限 $`z`$ 可取 $`Z`$ 或 $`Y`$。设 $`\mathcal C_z`$ 为不超过 $`n`$ 的 [227](227-mirror-parity.md) 单端保留合数，另要求无不超过 $`z`$ 的素因子。写

```math
 \nu f=\frac Hn\sum_{x\in\mathcal C_z} f(x),\qquad
 u_d(x)=\mathbf1_{d\mid x},\qquad D=n^{0.52}.
```

取任意固定 $`j\ge0`$，任意实矩阵 $`a_{11}=1,\ |a_{de}|\le\tau(d)^j\tau(e)^j`$，置

```math
 K(x,y)=\sum_{d,e\le D}a_{de}u_d(x)u_e(y).
```

则有一个固定 $`c>0`$，使得充分大时

```math
 \boxed{(\nu\otimes\nu)|K|\ge(1+c)^2,\qquad
 (\nu\otimes\nu)K\le1+c\quad\Longrightarrow\quad
 (\nu\otimes\nu)(-K)_+\ge c/2.} \qquad (1)
```

这里两端独立求和。结论尚未估计 $`x+y=w`$ 上的绝对质量。

## 1. 短除数的刘维尔平均

令 $`\lambda=(-1)^\Omega`$，$`p_n`$ 为单端保留素数的个数乘 $`H/n`$，所以 $`p_n=1+o(1)`$。对任意固定 $`A`$ 有

```math
 \sum_{d\le D}\tau(d)^j
 \left|\nu(\lambda u_d)-p_n\mathbf1_{d=1}\right|
 \ll_{A,j} h^{-A}. \qquad (2)
```

先把保留素数加回。它们全部大于 $`D`$，加回时恰好减去上式的素数项。再恢复所有不超过 $`n`$ 的 $`z`$ 粗数。这一步的误差由被删位置的 $`(H/n)\sum\tau^{j+1}`$ 控制。说明单端版本的预算如下。

- 平方因子代价由 $`O(n/Z)`$ 个位置和普通除数矩吸收。对平方自由粗数，仿 217 第 2 节，取最小的 $`\lfloor\omega/8\rfloor`$ 个素因子，对余因子作单端上筛，得任意固定次矩乘 $`H/n`$ 后至多 $`v^{O_j(1)}`$。短端点用同法在 $`n/H^{40}`$ 上作，额外节省 $`H^{-40}`$。
- 217 和 227 两条带中粗除数倒数和分别为 $`O(vH^{-1/4})`$ 和 $`O(vh/H)`$。固定带内除数 $`d`$，粗余因子个数 $`\ll nv/(dH)`$，因长度至少 $`n^{0.4}`$。由 Cauchy 与上项的固定次矩，损失小于任意固定 $`h`$ 的负幂。

在完整粗数上只需考虑粗 $`d`$。写 $`x=dr`$，则 $`\lambda(x)=\lambda(d)\lambda(r)`$。由 [212 第 1 节](212-rough-parity.md) 的积分证明，对 $`n^{0.48}\le T\le n`$ 一致有

```math
 \sum_{\substack{r\le T\\R_z(r)=1}}\lambda(r)
 \ll_B (T/H)h^{-B}.
```

为核对参数，记 $`s_0=H/\log z`$，其值是 $`v`$ 或 $`u`$。倒数和换成积分的误差仍小于任意对数负幂，因为 $`s_0\le h^{60}`$。分部求和在 $`0.2s_0`$ 前的代价为 $`O(n^{0.2})`$，此后用 212 的阶乘界，$`s_0\log s_0/\log h\to\infty`$。取 $`T=n/d`$，再用粗 $`d`$ 上 $`\sum\tau(d)^j/d\ll v^{O_j(1)}`$，得 (2)。

## 2. 同一个修正对所有除数都成立

在 231 取 $`\alpha=1/2`$。把式 (2) 的右边对所有五元组求和，补入素数仍按该篇规则平均。收集每个输入的系数，得到实函数 $`g`$，满足

```math
 |g|\le C,\quad \lambda g\le0,\qquad
 \nu(g u_d)=\gamma_n\mathbf1_{d=1}\quad(d\le D),\qquad
 \gamma_n\gg1. \qquad (3)
```

确实，重数界给第一个条件，三、五层取正号而四层取负号。全部输入在两个筛限下均保留。把 231 的恒等式按常数项 $`a_1`$ 齐次化，左边是 $`12a_1`$。逐个取系数基向量即得 (3)，其中 $`\gamma_n`$ 为五元组数乘 $`12H/n`$，也有常数上界。这里两次使用的式 (2) 分属两篇。

固定充分小的 $`\epsilon>0`$ 使 $`\epsilon C\le 2`$。于是

```math
 t=\lambda+\epsilon g,\qquad |t|\le1,\qquad
 \nu(tu_d)=r_n\mathbf1_{d=1}+e_d,\quad r_n=p_n+\epsilon\gamma_n.
```

有 $`1+2c\le r_n\ll1`$，且 $`\sum\tau(d)^j|e_d|\ll_{A,j} h^{-A}`$。单端直接得到 $`\nu|B|\ge 1+c`$，这里 $`B`$ 用 231 的定义且 $`|a_d|\le\tau(d)^j`$。若它在合数上同号，加回素数后全列均值 $`p_n+\nu B`$ 必小于 $`-c/2`$ 或大于 $`2+c/2`$。因此均值 0 与 2 都不能由同号合数列达到。

## 3. 任意系数矩阵

在独立直积上测试 $`t(x)t(y)`$。有限和换序得

```math
 (\nu\otimes\nu)|K|
 \ge \sum_{d,e}a_{de}\nu(tu_d)\nu(tu_e)
 \ge r_n^2-2r_n E-E^2,\qquad E=\sum_d\tau(d)^j|e_d|.
```

这就证明 (1)，第二式只需用 $`|K|=K+2(-K)_+`$。两端也可分别使用两个不同的筛限。这里用的是有限张量积上的对偶测试，不需要假设局部矩阵值本身满足所需的方向。下一步检验在 [224](224-smooth-blocks.md) 的双短截点内，独立均值大于 1 时给实际和数增加的主项能否忽略。

[TensorCost.lean](../lean/TensorCost.lean) 按 [009](009-marks.md) 严格通过 7 条有限声明，限标准三公理。包含修正的点态界、张量积换序、测试不等式与负部代价。解析估计为纸面推导，原题未证。
