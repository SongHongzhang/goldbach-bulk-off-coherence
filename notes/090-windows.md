# 090 · 余弦平均接近 1 时，素数能量集中在哪些弧上

2026-12-14 · [题面](../README.md) · [Lean](../lean/WindowEnergy.lean)

沿用题面的 $`S_n,K_n,L_n`$。令 $`D=\sqrt n`$、$`P=n^{7/100}`$。在单位圆上，以每个分母 $`q\le P`$ 的既约分数为中心，画出半径 $`6P/(qD)`$ 的弧，记其并为 $`\mathcal W`$。这些弧对充分大的 $`n`$ 互不相交。它们比题面主弧宽得多。

本篇证明如下无条件的纸面估计。

```math
 \int_{\{|K_n|>39/40\}\setminus\mathcal W}|S_n(\alpha)|^2\,d\alpha
 \ll n^{199/200}.
 \qquad (1)
```

例如，要控制 [089](089-four-steps.md) 的多步平均，可将 $`K_n^r`$ 在宽弧之外分成两段。高值段由 (1) 处理，低值段可保留两个余弦因子，提取 $`(39/40)^{r-2}`$。这还留下宽弧上的带符号积分。式 (1) 不覆盖整个 $`K_n>1/2`$ 区域。

## 1. 变化次数和窗口数

令 $`L=L_n`$、$`x_j=\cos(2\pi 2^j\alpha)`$，于是 $`x_{j+1}=2x_j^2-1`$。由

```math
 x_j+\frac12+\frac{x_{j+1}-x_j}{3}
 =\frac23(x_j+1/2)^2
```

可知 $`K_n\ge-1/2-O(1/L)`$。为估计另一端，置 $`f(x)=\tfrac25\max(0,-x)`$。在 $`[-1,1]`$ 上有

```math
 1-x-f(x)+f(2x^2-1)\ge\frac75\,\mathbf1_{x\le0}.
 \qquad (2)
```

正数时直接成立。若 $`x=-u\le0`$，在 $`u\le3/4`$ 用 $`f(2u^2-1)\ge2(1-2u^2)/5`$，在其余部分只用非负性。累加 (2)，当 $`K_n>39/40`$ 时，$`1\le j\le L`$ 中至多 $`L/56+O(1)`$ 个满足 $`x_j\le0`$。

取二进制展开，二进有理数选末尾全零的版本。若第 $`j+1,j+2`$ 位不同，则 $`x_j\le0`$。所以只需保留如下数量的前 $`L+2`$ 位窗口。

```math
 4\sum_{a\le L/56+O(1)}\binom La
 \ll 55^{L/56}(56/55)^L
 \le 2^{29L/224}\le n^{29/448}.
 \qquad (3)
```

第一步在和中插入 $`55^{-a}`$，第二步用 $`56^{224}<2^{29}55^{220}`$。每窗长至多 $`1/(2D)`$。只对窗中留在 $`\mathcal W`$ 外的部分求积，有此部分时在其中取一点 $`\theta`$。由 Dirichlet 逼近，有既约 $`a/q`$ 满足

```math
 P< q\le D/P,\qquad
 |\theta-a/q|\le P/(qD)\le 1/q^2 .
 \qquad (4)
```

此处及下文的距离均可取模 1。逼近参数为实数 $`R\ge1`$ 时，对 $`0,\ldots,\lfloor R\rfloor`$ 倍的点用圆周最小间距，得到分母不超过 $`R`$ 且分子误差至多 $`1/R`$。

## 2. 双线性和的局部平方积分

设 $`n^{1/12}\ll A\ll n^{5/12}`$，考虑

```math
 F(\alpha)=\sum_{A\le k<2A} a_k
 \sum_{\ell\le n/k} b_\ell e(k\ell\alpha),
 \qquad |a_k|,|b_\ell|\le n^{o(1)} .
```

取 $`N=\lfloor D\rfloor`$。在整个窗口上 $`|\alpha-\theta|\le1/(2N)`$。Fejér 核

```math
 \mathcal F_N(t)=\frac1N\left|\sum_{j=0}^{N-1}e(jt)\right|^2
 =\sum_{|h|< N}(1-|h|/N)e(ht)
```

在这段上至少为 $`4N/\pi^2`$，由正弦商即得。先对 $`k`$ 用 Cauchy，再以 $`\mathcal F_N(\alpha-\theta)/N`$ 的常数倍控制窗口指标。在全圆展开积分后，上界为 $`O(A n^{o(1)}/D)`$ 乘以下非负实数

```math
 \sum_{\ell,\ell'\le n/A} b_\ell\overline{b_{\ell'}}
 \sum_{\substack{A\le k<2A\\ k\max(\ell,\ell')\le n}}
 (1-k|\ell-\ell'|/N)_+\,e(k(\ell-\ell')\theta).
```

现在取 $`v=\ell-\ell'`$。内层的尖截点仍是一个区间端点。三角权单调递减，故内和至多为常数乘 $`\min(A,1/\|v\theta\|)`$，其中 $`\|\cdot\|`$ 表示到整数的距离，距离为零取 $`A`$。每个 $`v`$ 至多有 $`n/A`$ 对，且 $`|v|\le D/A`$。由此得到

```math
 \begin{aligned}
 \int_{\text{窗}}|F|^2
 &\ll \frac{n^{1+o(1)}}{D}
 \left(A+\sum_{1\le v\le D/A}\min(A,1/\|v\theta\|)\right)\\[3pt]
 &\ll n^{1+o(1)}
 \left(\frac A D+\frac1q+\frac1A+\frac qD\right)
 \ll n^{0.93+o(1)} .
 \end{aligned}
 \qquad (5)
```

第二行把正整数分成长度 $`\lfloor q/2\rfloor`$ 的块。由 (4)，每块中各相位间距至少 $`1/(2q)`$，最近的一项付 $`A`$，其余合计 $`O(q\log n)`$。只在完成 $`k`$ 求和后才对 $`\ell,\ell'`$ 取绝对值。

## 3. 单个长变量

若有一个无权或带单个对数的自由变量 $`u>n^{1/3}`$，其余变量的乘积 $`m\le M=n^{2/3}`$，系数仍为 $`n^{o(1)}`$，则在 $`mu\le n`$ 下按 $`u`$ 求几何和，分部求和去对数。只需控制

```math
 G(\alpha)=\sum_{m\le M}\min(n/m,1/\|m\alpha\|).
```

若 $`|\alpha-b/r|\le r^{-2}`$ 且分数既约，$`r\le 2n`$，则 $`G\ll(n/r+M+r)\log(2n)`$。按上节分块，第一块与 0 也分离，往后第 $`j`$ 块的最近项付 $`O(n/(jr))`$。$`r=1`$ 时直接求和即可。

现对窗内每个宽弧外的 $`\alpha`$ 另取 Dirichlet 逼近 $`a/q`$，使 $`P< q\le D`$、$`\beta=\alpha-a/q`$ 满足 $`|\beta|\le1/(qD)`$。有

```math
 G(\alpha)\ll \left(M+D+\frac{n}{q(1+n|\beta|)}\right)\log(2n).
 \qquad (6)
```

当 $`n|\beta|\le1`$ 时用原分数。否则以 $`2/(q|\beta|)`$ 为参数再作一次逼近，得不同的 $`b/r`$，$`|r\alpha-b|\le q|\beta|/2`$。由 $`1\le qr|\beta|+q^2|\beta|/2`$ 知 $`1/(2q|\beta|)\le r\le2/(q|\beta|)`$，代入即得 (6)。

对 $`Q\le q<2Q`$，相关分数在长度 $`O(1/D)`$ 内，间距至少 $`1/(4Q^2)`$。故每窗至多涉及 $`O(1+Q^2/D)`$ 个分数。对每个分数将 (6) 末项的平方积分延长到整条实线，去掉对数后只付 $`O(n/Q^2)`$。合并二进段及常数项，每窗宽弧外的平方积分至多为

```math
 n^{o(1)}\left(M^2/D+n/P^2+n/D\right)\ll n^{0.86+o(1)}.
```

## 4. 从整系数到题面素数

令 $`b=\mu\mathbf1_{[1,n^{1/3}]}`$，$`\mathbf1`$ 表示常数函数，$`\delta_1`$ 为 Dirichlet 卷积单位。因为 $`\delta_1-b*\mathbf1`$ 支撑在 $`n^{1/3}`$ 以上，其三次卷积在 $`[1,n]`$ 上为零。与 $`\Lambda`$ 卷积并展开，用 $`\Lambda*\mathbf1=\log`$ 得

```math
 \Lambda=\sum_{i=1}^3(-1)^{i-1}\binom3i
 b^{*i}*\mathbf1^{*(i-1)}*\log
 \quad\text{在 }[1,n]\text{ 上}.
```

固定变量顺序，若有超过 $`n^{1/3}`$ 的自由变量，按首个这样的变量分组并用第 3 节。其余情形所有变量均不超过 $`n^{1/3}`$。取乘积首次达到 $`n^{1/12}`$ 的最短前缀，乘积 $`k\le n^{5/12}`$，其余乘积记作 $`\ell`$。先固定前缀长度，首次达到门槛的条件全在前缀内，两组系数只通过 $`k\ell\le n`$ 联系。按 $`k`$ 倍增分段即可用 (5)。若总积仍小于门槛，平凡估计足够。系数界来自固定阶约数界，分组总数为 $`O(\log n)`$。

最后由 Parseval，去掉素数高次幂及 $`p^3\le n`$ 的素数只需另计 $`O(\sqrt n\log^2 n)`$ 的全圆平方积分。对各部分用平方和不等式，由 $`0.93+29/448<199/200`$ 得 (1)。

## 5. 核验范围

[WindowEnergy.lean](../lean/WindowEnergy.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/WindowEnergy.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.WindowEnergy.step | (2) 的逐点不等式 |
| BOC.WindowEnergy.changes | 对满足倍角递推的序列累加 (2) |
| BOC.WindowEnergy.entropy | (3) 的整数幂比较 |
| BOC.WindowEnergy.triangle | 非负递减权下的复数和由首权乘部分和上界控制 |

窗口覆盖、卷积拆分和局部积分为纸面证明。下一步在 $`\mathcal W`$ 上估计固定多步的带符号平均。题面的单步下界仍未证。
