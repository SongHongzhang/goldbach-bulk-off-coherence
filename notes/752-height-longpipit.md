# 752 · 调整模数窗口，用一次正交投影吸收题定主弧

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightLongPipit.lean)

[749 式 (3)](749-height-greypipit.md) 留下一个逐中心的高度上界。本篇将扣除参照后的高度换成同一向量的两项能量之差。输入只需一张单端素数表。投影只按分母选取，**不必输入主弧积分或任何双素数计数**。关键是选对大模数窗口的位置。一般结论均为纸面。

## 1. 窗口和向量

写 $`H=\log n`$，这里的 $`Q=\lfloor\log_2(n+2)\rfloor^2`$ 为题定弧参数。$`s`$ 等权取题定正负二幂，$`v=n`$ 或 $`n+s`$。用 $`P(x)=[x\le n,\ x\text{ 为奇素数}]\log x`$，其余下标取零。取固定 $`B\ge0`$，$`H^{-B}\le\delta\le1`$，尖括号表示在 $`1\le u\le1+\delta`$ 均匀积分平均。置

```math
 T(t)=\int_{-t}^t\left(\frac{\sin\pi r}{\pi r}\right)^2 dr,\qquad
 C_T=\int_1^\infty(1-T(t))\,\frac{dt}t,\qquad
 \alpha_0=\frac{\exp(1+\langle\log u\rangle-C_T)}{2\pi}.
```

取 $`K=\alpha Q,\ Y=n/K,\ Z=Y/H^{4+3B}`$，其中 $`\alpha`$ 可在任一固定正紧区间内变动。对每个整数 $`Y< d\le(1+\delta)Y`$，作向量

```math
 A_d(r)=\sum_{x\equiv r\bmod d} P(x),\qquad
 U_d(r)=\frac1d\sum_{\substack{q\mid d\\q>Z}}\sum_x P(x)c_q(r-x).
```

$`c_q`$ 为 Ramanujan 和。按模 $`d`$ 的加性字符展开，$`U_d`$ 正是保留最简分母大于 $`Z`$ 的正交投影。各模数作直和。令 $`R_v`$ 作用为 $`r\mapsto v-r`$，$`\tau_s`$ 作用为 $`f(r)\mapsto f(r-s)`$。置

```math
 W=(I-\mathbb E_s\tau_s)^{1/2}U,\qquad
 \Pi_\pm=(I\pm R_n)/2 .
```

平均平移自伴，范数至多一，且与反射交换，故平方根有意义。**取 $`\alpha=\alpha_0`$ 时**，对每个充分大偶数一致有

```math
 \boxed{\frac{\|\Pi_+W\|^2-\|\Pi_-W\|^2}{n\delta Y}
 =\frac{J(n)}n+o(1).} \qquad (1)
```

所以 [749](749-height-greypipit.md) 左侧等于相反次序的能量差加小量。尚未得到所需的能量不等式。

## 2. 将非零倍数换成小模数

记 $`C_v=\sum_{x+y=v}P(x)P(y)`$，$`a_v(q)=\mu^2(q)c_q(v)/\varphi(q)^2`$，$`F(t)=\langle(1-tu)_+\rangle`$。先不作投影。有

```math
 \frac{\sum_d (A_d,R_vA_d)}{n\delta Y}
 =\frac{C_v}n+2\sum_{k\le K} F(k/K)\sum_{q\mid k}a_v(q)+o(1). \qquad (2)
```

左边按 $`x+y-v`$ 展开。零值重复次数为 $`\delta Y+O(1)`$，取整误差可略。其余写为 $`\pm kd`$，$`1\le k\le 2K`$。固定正负号及 $`k`$，改为在正方形 $`[0,n]^2`$ 内取带

```math
 kY< \pm(x+y-v)\le k(1+\delta)Y,\qquad x+y\equiv v\bmod k .
```

面积为 $`k\delta Y(nF(k/K)+O(\sqrt n))`$，因沿和数的截面密度为 $`(n-|x+y-n|)_+`$。按 [001 第 2 节](001-multiples-of-six.md) 所用的 Siegel–Walfisz 定理，带内加权计数为面积乘

```math
 \frac{\#\{a\bmod k:(a(v-a),k)=1\}}{\varphi(k)^2}
 =\frac1k\sum_{q\mid k}a_v(q)
```

再加任意固定对数幂节省的 $`O_D(n^2H^{-D})`$。等号按素数幂验证，模素数禁去一个或两个类。误差先对每个 $`x`$ 的纵区间用两次前缀估计，再对分段线性的截面长度按 $`x`$ 分部求和，其总变差 $`O(n)`$。非单位素数只可能整除 $`k`$。所有步骤对固定次对数幂的模数可用，选择 $`D`$ 覆盖模数、类数及窗口宽度损失。面积式的误差按平凡界加总亦为小量。故得 (2)。

## 3. 去掉小分母

记 $`D_0=K H^{3+B}`$。对 $`q\le D_0`$，单位频率上的 $`\sum P(x)e(ax/q)=n\mu(q)/\varphi(q)+O_D(nH^{-D})`$，这里 $`e(t)=e^{2\pi i t}`$。因此模 $`d`$ 中分母 $`q\mid d`$ 的反射积为 $`n^2 a_v(q)/d`$ 加可略误差。对模数求和用

```math
 \sum_{d:\ q\mid d}1/d=\frac{\delta}q\langle1/u\rangle+O(1/Y).
```

其余 $`D_0< q\le Z`$ 的总能量除以 $`n\delta Y`$ 为

```math
 \ll\frac H\delta\left(\frac K{D_0}+\frac ZY\right)=o(1).
```

确实，对 $`L< q\le2L`$ 的既约分数，指数和的平方模之和至多 $`O((n+L^2)nH)`$。用间距 $`1/(4L^2)`$ 的不交小区间，取各区间上平方模均值加导数绝对积分，再用 Parseval 和 Cauchy 即得，因指数和的导数二范数至多原来的 $`2\pi n`$ 倍。每个分母乘 $`\sum_{d:q\mid d}1/d\ll1/L`$，分段作几何求和。反射保分母，故同一界也控制反射积。

将 (2) 中 $`k=qh`$，逐个 $`u`$ 用等差求和。置

```math
 \Omega_0(x)=1-\frac{\{x\}(1-\{x\})}x
 =x-2\sum_{h\ge1}(1-h/x)_+,\qquad
 f(t)=\langle\Omega_0(t/u)\rangle-[t\ge\alpha]T(t/\alpha).
```

按 [001](001-multiples-of-six.md) 和 [712](712-height-magpiejay.md) 的截断估计，令 $`M(v)`$ 为冻结主弧上频率 $`v`$ 对应的积分实部。于是

```math
 \frac{\sum_d(U_d,R_vU_d)}{n\delta Y}
 =\frac{C_v-M(v)}n-\sum_{q\ge1}a_v(q)f(K/q)+o(1). \qquad (3)
```

其中已将低段和延至无穷，下节给出绝对尾界。若只取 $`\alpha=8`$，$`f\ge0`$，确实可以再给低分母分配收缩系数。下面直接算出整段残差，从而只用删除分母这一种操作。

具体地，$`t\ge8`$ 时 $`1-\langle\Omega_0(t/u)\rangle\le3/(8t)`$，而 $`1-T(x)\ge(1-1/\pi)/(\pi^2 x)`$ 对 $`x\ge1`$ 成立，在余弦尾积分上分部一次即可。故此时 $`0\le f(t)\le t\langle1/u\rangle`$，$`t< 8`$ 时亦然。在 (3) 的构造中将 $`q\le D_0`$ 的块从原向量恢复，并乘 $`\sqrt{f(t)/(t\langle1/u\rangle)}`$，$`t=K/q`$，就会加回残差。

## 4. 对随中心改变的除数权作积分

令 $`b_v(q)=q a_v(q)`$，$`w_v(m)=[\mathrm{rad}(m)\mid v]`$，其中根基为不同素因子的乘积。写

```math
 A_v(x)=x^{-1}\sum_{m\le x}w_v(m),\qquad
 L_v=\prod_{p\nmid v}(1-1/(p-1)^2).
```

有 $`b_v=w_v*h_v`$，此处为 Dirichlet 卷积。若 $`p\mid v`$，则 $`h_v(p)=1/(p-1),\ h_v(p^2)=-p/(p-1)`$。否则只有 $`h_v(p)=-p/(p-1)^2`$。其余正次幂取零。故 $`\sum |h_v(d)|/d`$ 有逐项统一可和的乘性上界，$`\sum h_v(d)/d=L_v`$。特别是 $`\sum_{q\le x}|b_v(q)|\ll x`$。由 $`|f(t)|\ll\min(t,1/t)`$，(3) 中延长的尾为 $`O(K/D_0)`$。

**密度引理。** 对固定 $`c>0`$，$`A_v(cx)-A_v(x)=o(1)`$，对 $`v`$ 一致。只看至多 $`\max(1,c)x`$ 且不整除 $`v`$ 的禁素数。若倒数和至多固定 $`D`$，两次容斥取到固定阶 $`r`$，下一层误差至多 $`D^{r+1}/(r+1)!`$。各固定阶的取整及超过相应区间的乘积，造成的误差均为 $`o(1)`$，因为至多 $`r`$ 个不同素因子的整数密度为零。后者只需先取固定有限素数集，由中国剩余定理，整除个数的均值为素数倒数和，方差不超过均值，再令该集合扩大。若倒数和大于 $`D`$，取和在 $`[D,D+1]`$ 的子集，按前一论证两密度都至多 $`e^{-D}+o(1)`$。依次增大阶数和 $`D`$ 得证。

由此及卷积的统一尾界，对固定 $`c>0`$，

```math
 \frac1K\sum_{q\le cK} b_v(q)=cA_v(K)L_v+o(1).
```

同理在固定比例的任一区间内，用 $`|h_v|`$ 和 $`w_v`$ 得绝对质量除以 $`K`$ 至多为常数乘区间相对长度加 $`o(1)`$。故对 $`f(1/u)/u`$ 作阶梯逼近，得到

```math
 \sum_q a_v(q)f(K/q)=A_v(K)L_v\int_0^\infty f(t)\,\frac{dt}t+o(1).
```

两尾由绝对质量界控制。在紧区间内，唯一可能的跳点可用一个网格区间隔离，其余部分等度连续，故也允许窗口参数变动。

## 5. 常数与方向

在 $`(0,1)`$ 上 $`\Omega_0(x)=x`$。逐段积分及 Stirling 公式给出

```math
 \int_0^\infty(\Omega_0(x)-[x\ge1])\,\frac{dx}x
 =1-\sum_{j\ge1}\left((2j+1)\log(1+1/j)-2\right)
 =\log(2\pi)-1.
```

求到 $`m`$ 时，被减去的和为 $`(2m+1)\log(m+1)-2\log(m!)-2m`$。分别移动两个阶跃点，得到

```math
 \int_0^\infty f(t)\,\frac{dt}t
 =\log(2\pi)-1-\langle\log u\rangle+\log\alpha+C_T
 =\log(\alpha/\alpha_0).
```

选择 $`\alpha_0`$ 后，(3) 中每个和数的残差均为小量，包括奇异级数大的中心。对中心减去移位平均，用 $`\tau_s R_n=R_{n+s}`$ 以及 [001](001-multiples-of-six.md) 的截平估计即得 (1)。对数窗口宽度趋零时，可直接取常数 $`e^{1-C_T}/(2\pi)`$，因为 $`0\le A_v(K)L_v\le1`$。

**剩余问题。** 这一向量还重复使用同一最简分母。下一步检验能否在窗口中只取最简分母本身，每个分母只用一次，同时重新校准常数，并把反射差做成整数张量的高度比较。最终仍需逐中心控制奇部超过偶部的量。

Lean 核截面和、卷积局部因子、奇偶差和常数消去。有限实验对 48 个窗口核换序和投影，核 2,224 对正交块、1,600 个局部密度及 900 个分段求和恒等式。没有用有限计算代替一致误差估计。
