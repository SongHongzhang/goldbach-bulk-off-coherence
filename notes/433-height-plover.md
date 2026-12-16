# 433 · 两张远表的交叠在均方中恢复中心

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightPlover.lean)

[432](432-height-kestrel.md) 保留覆盖过的边，每条最多计一次。这里改用放大后的抽样值，允许它略高于真实值。只读两张远表，可以把**固定精度下的逐点下界**转成**正比例的远表交叠下界**。下面的均方估计对每个充分大的偶数成立，平均只在辅助和数上进行。

## 1. 估计与抽样

沿用 432 的 $`H=\log n,h=1+\log H,P_0,S_0`$。固定 $`K\ge1`$，置

```math
 z=Kh,\qquad D=\prod_{\ell\le z}\ell,\qquad \rho=D/\varphi(D).
```

$`\ell`$ 总取素数。独立均匀选 $`u,w`$，分别为 $`[4n,5n],[11n,12n]`$ 中的 $`D`$ 倍数。对表 $`A_u,A_w`$ 取行支撑，即 $`A_t A_t^{\mathsf T}`$ 的对角元。用整数反射 $`p\mapsto n-p`$ 匹配两组命中的端点，限制在 $`P_0\times S_0`$。得到部分匹配 $`B`$，不需要 432 的中间表。

为分析其秩，令 $`E=\{p\in P_0:n-p\in S_0\}`$，$`c_0=|E|`$。则

```math
 r=\mathrm{rank} B
 =\sum_{p\in E}{\bf1}_{u-p\ {\rm prime}}{\bf1}_{w-n+p\ {\rm prime}} .
```

所有端点均在对应的高素数截断内。证明

```math
 \boxed{\mathbb E_{u,w}\left|
 \frac{H^4}{n\rho^2}r-\frac{H^2}n c_0\right|^2
 \le C/K^2+o_K(1).} \qquad (1)
```

$`C`$ 是绝对常数。构造输入包括反射和两张带位置的表。只给两张表的秩并不提供这些数据。

## 2. 用短分母近似两端素数权

记 $`e(t)=\exp(2\pi i t)`$。在整数区间 $`[1,12n]`$ 上令

```math
 f(x)=(\log x){\bf1}_{x\ {\rm prime}},\qquad
 g(x)=\sum_{q\le M}\frac{\mu(q)c_q(x)}{\varphi(q)},\qquad M=H^T ,
```

区间外补零。这里 $`c_q`$ 为 Ramanujan 和。给定 $`A=10K+30`$，取固定 $`T>4A+40`$。对通常的有限 Fourier 和有

```math
 \|\widehat{f-g}\|_\infty\ll_K nH^{-A},\qquad
 \sum_x(|f(x)|^2+|g(x)|^2)\ll_K nH^2. \qquad (2)
```

事实上在 $`q\le M`$ 的既约点半径 $`2M/n`$ 内，由 [001 第 2 节](001-multiples-of-six.md) 的 Siegel–Walfisz 近似，$`f`$ 给出的主项为连续区间积分乘 $`\mu(q)/\varphi(q)`$。用几何和替代积分只花 $`O(1+M)`$，正好是 $`g`$ 的对应频率。其他频率因间距至少 $`1/M^2`$，合计绝对值至多 $`O(M^4)`$。弧外按 [178 第 4 节](178-pair-mask.md) 用 Dirichlet 逼近及 [Vinogradov–Vaughan 界](https://math.berkeley.edu/~avizeff/additive/talk_17.pdf#page=7)，$`f`$ 受 $`O((n/\sqrt M+n^{4/5})H^4)`$ 控制。$`g`$ 的最近频率只花 $`O(n/M)`$，其余仍为对数幂。平方和界由展开得到，对角只需 $`\sum_{q\le M}1/\varphi(q)\ll\log(2M)`$，非对角总量至多 $`O(M^6)`$。

令

```math
 X(F,G)=\frac{H^2}{n\rho^2}\sum_{p\in E}F(u-p)G(w-n+p).
```

由 (2)，$`X(f,f)-X(g,g)`$ 的均方为 $`o_K(1)`$。例如先固定 $`w`$，对 $`u`$ 作全轴 Parseval，未归一化的 $`X(f-g,f)`$ 内和的平方总和至多

```math
 \|\widehat{f-g}\|_\infty^2 \sum_{p\in E}|f(w-n+p)|^2 .
```

再对 $`w`$ 求和。回到所抽样的两段除以 $`\gg n^2/D^2`$，加上归一化，至多为 $`O_K(D^2 H^{6-2A})`$，因 $`D\le H^{2K}`$ 而趋零。另一项 $`X(g,f-g)`$ 交换两侧即可。此处不用算术级数上的次弧上确界。

## 3. 取样模数留下哪些频率

在 $`x=u-p`$ 或 $`w-n+p`$ 上，$`(x,D)=1`$。将平方自由分母拆为 $`d q`$，$`d\mid D,(q,D)=1`$。由 $`c_d(x)=\mu(d)`$，

```math
 \frac{g(x)}{\rho}=\sum_{\substack{q\le M\\(q,D)=1}}
 \frac{\mu(q)c_q(x)}{\varphi(q)}\,b_q,\qquad
 b_q=\frac1\rho\sum_{\substack{d\mid D\\dq\le M}}\frac1{\varphi(d)}.
```

故 $`0\le b_q\le1`$，$`b_1=1`$。设 $`F(t)=(H^2/n)\sum_{p\in E}e(pt)`$。展开 $`X(g,g)`$，两侧分别取既约频率 $`\alpha,\beta`$，分母为 $`q,s`$，其项除系数外为

```math
 e(u\alpha+(w-n)\beta)\,F(\beta-\alpha).
```

去掉 $`(0,0)`$ 即减去 $`F(0)`$。平方平均后只留相同频率对，误差为 $`o_K(1)`$。因为分母与 $`D`$ 互素，乘 $`D`$ 后不同频率仍差至少 $`1/M^2`$（圆周距离），故每项非对角平均至少有一侧节省到 $`O(DM^2/n)`$。总项数和最大系数均只为对数幂。

## 4. 按频率差的分母分组

在剩下的非负和中去掉 $`b_q^2 b_s^2`$。对固定的差 $`\gamma=\beta-\alpha`$，分母记为 $`j`$。用中国剩余定理在每个 $`\ell>z`$ 上独立比较平方系数的总质量，放宽 $`q,s`$ 的大小限制。

- 差分量为零时，零零给 1，两个相同非零分量再给 $`(\ell-1)^{-3}`$。
- 指定非零差分量时，一端为零的两种选择及其余选择共给 $`2/(\ell-1)^2+(\ell-2)/(\ell-1)^4\le3/(\ell-1)^2`$。

所以 $`\gamma=0`$ 去掉零零后总质量 $`O(z^{-2})`$。对其余差，设

```math
 B(j)=\sum_{a\bmod j}^{*}|F(a/j)|^2.
```

由 [003 第 2 节](003-energy.md) 有 $`F(0)\ll h`$。故均方至多为绝对常数乘

```math
 h^2/z^2+\sum_{\substack{1< j\le M^2\\ (j,D)=1\\j\ {\rm squarefree}}}
 \frac{3^{\omega(j)}}{\varphi(j)^2}B(j) \qquad (3)
```

再加 $`o_K(1)`$。逐分母估计对小素分母不够，需要把它们一次放在同一个循环群上。

## 5. 一个模数同时控制一段素分母

令 $`L=\prod_{z < \ell\le z^2}\ell`$。这里 $`L=\exp(O(z^2))=n^{o_K(1)}`$。对 $`b=L`$ 或 (3) 中任一 $`j`$，每个类都有

```math
 E_a(b):=\#\{p\in E:p\equiv a\bmod b\}\ll\frac{nh}{bH^2}. \qquad (4)
```

具体地，在 $`p=a+bt`$ 上沿用 003 的两根大筛，删去整除 $`b`$ 的筛素数，其他素数的禁类数仍为 1 或 2，根合并恰在整除 $`n`$ 时发生。区间长度取 $`X=\lceil n/b\rceil+1`$，筛到 $`X^{1/16}`$，两端素数均超过筛限。$`\log X\ge H/2`$。删去的欧拉因子至多花

```math
 \prod_{\ell\mid b}(1-2/\ell)^{-1}=O(1).
```

对于 $`L`$ 由 Mertens 乘积公式。对于 $`j`$，用 $`\sum_{\ell\mid j}1/\ell\le 2T\log H/(z\log z)=o_K(1)`$。所以 (4) 中常数可取绝对常数，起效点依赖 $`K`$。

有限 Parseval 给出

```math
 \sum_{a\bmod b}|F(a/b)|^2
 =b(H^2/n)^2\sum_{a\bmod b} E_a(b)^2 \ll h^2.
```

取 $`b=j`$ 得 $`B(j)\ll h^2`$。取 $`b=L`$ 更有 $`\sum_{z < \ell\le z^2}B(\ell)\ll h^2`$，因为不同素分母的既约频率不交。因此这段素数在 (3) 中只给 $`O(h^2/z^2)`$。超过 $`z^2`$ 的素分母用平方倒数尾和。合数分母至少含两个素因子，故其系数和至多为

```math
 \sum_{r\ge2}\frac1{r!}\left(\sum_{\ell>z}\frac3{(\ell-1)^2}\right)^r\ll z^{-2}.
```

合并得 $`\mathbb E|X(f,f)-F(0)|^2\ll h^2/z^2+o_K(1)`$。两端命中的对数权之积一致为 $`H^2(1+O(1/H))`$，$`X(f,f)`$ 的二范数至多 $`O(h)`$。去掉对数权只花 $`O(h/H)`$ 的二范数，证明 (1)。

## 6. 合格性与单侧门槛

两张远表还可同时要求 432 的合格性。说明为何这里较大的 $`D`$ 不会耗尽好样本。重做 [430 第 1 节](430-height-gull.md) 的估计，辅助分母上限用 $`M`$，次弧上确界用 (2) 证明中的 $`nH^{-A}`$。Parseval 后在 $`D`$ 倍数上取平均，即使损失 $`D`$ 仍可忽略。对任意固定移位 $`b`$ 和 $`q\le M`$，$`t`$ 在任一抽样段取 $`D`$ 倍数，有

```math
 \mathbb E_t |c_q(t+b)|\ll\sum_{d\mid q}(d,D)\le \tau(q)(q,D).
```

这是计数 $`d\mid t+b`$ 后的上界。均值中的主弧截尾误差于是至多为常数乘

```math
 \frac1H\sum_{q\ge1}\frac{\mu(q)^2\sqrt q\,\tau(q)(q,D)}{\varphi(q)^2}
 \ll H^{-1}\exp(O(\sqrt z))=H^{-1+o_K(1)}.
```

这里用 $`\min(1,q/H^2)\le\sqrt q/H`$，在 $`\ell\le z`$ 的欧拉因子只花 $`1+O(1/\sqrt\ell)`$，其余绝对收敛。移位长度变化可分成常数个组，并以整段的非负上界估计。故两张表不同时合格的概率为 $`o_K(1)`$。

用 [432 第 4 节](432-height-kestrel.md) 的矩阵 $`Z`$ 和维数 $`d_0`$，把其中的 $`B`$ 换成本篇的两端匹配。按 [12 月 14 日稿的两点局部值](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，令

```math
 U=\frac{2H^4}{n\rho^2}\frac{25}{16}
 \left(e^{P_1(Z)}-\frac{d_0}5\right)-\frac{2H^2 k}{nN}.
```

$`k,N`$ 仍是 [429](429-height-petrel.md) 的移位计数和移位数。先取足够大的固定 $`K`$，由 (1) 可使

```math
 \left|U-\frac{2H^2}{n}(c_0-k/N)\right|>1/4608
```

的概率小于 $`1/8`$。故只须对每个充分大偶数证明

```math
 \boxed{\mathbb P\{u,w\ {\rm both\ good},\quad U\ge\Delta M(n)/n-1/2304\}\ge 1/4 .} \qquad (5)
```

取一个同时通过误差要求的样本，用 $`c_0\le c`$ 和 [426 第 4 节](426-height-quail.md) 的归约，余下 $`1/4608`$ 支付渐近误差。只找到一对达标样本不够，放大后的秩可高估中心。均方控制了离中心的距离，没有提供中心本身的下界。

Lean 核验反射、系数、素处分量、二阶矩、权重与单侧合成的有限运算。整数表、筛法、Fourier 估计、抽样及极限均为纸面证明。(5) 未证。下一步把反射交叠写成两个行投影的带符号相关，检查无交叠假设会迫使哪些可独立控制的方向出现偏差。
