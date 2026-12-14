# 105 · 素数支撑上，移位矩阵的算子范数趋于零

2026-12-14 · [题面](../README.md) · [改权代价](104-pair-cost.md) · [Lean](../lean/PowerSieve.lean)

单看一个素数，未必容易排除大量二次幂邻居。下面让反射连续走固定的偶数步，只对终点筛掉小素数。关键是选一组分母，既有足够的筛权，又能在平方后继续使用子群指数和。

## 1. 矩阵与结论

记 $`P=P_n`$、$`H=\log n`$、$`h=\log H`$、$`L=L_n`$。在 $`\mathbb R^P`$ 上取两个实对称矩阵

```math
 C_{pr}=\mathbf1_{p+r=n},\qquad
 A_{pr}=\frac1{2L}\sum_{j=1}^L
 (\mathbf1_{p+r=n+2^j}+\mathbf1_{p+r=n-2^j}).
```

再令 $`F`$ 为题面二次型的矩阵，即 $`b^{\mathsf T}F b=J_b`$。下文证明存在绝对常数 $`\eta>0`$ 使

```math
 \|A\|_{2\to2}\ll h^{-\eta},\qquad
 \|F-C\|_{2\to2}\ll h^{-\eta}.\qquad (1)
```

这是使用外部指数和定理的纸面结论。这里只压低乘子带来的算子误差。对真实权 $`w(p)=\log p`$，$`\|w\|_2^2/n\sim H`$，所以 (1) 单独给出的积分误差仍超过题面预算。

## 2. 怎样让筛分母的每个大约数都可用

对奇整数 $`d>1`$，记 $`r_d`$ 为 2 的乘法阶。存在固定 $`D_0`$，对任意充分大 $`z`$ 可取一族奇平方自由数 $`\mathcal D\subset[1,z]`$ 满足

```math
 \sum_{d\in\mathcal D}\frac1{\varphi(d)}\gg\log z,\qquad
 e\mid d,\quad d\in\mathcal D,\quad e>D_0
 \ \Longrightarrow\ r_e\ge e^{1/5} .\qquad (2)
```

先以所有奇平方自由数 $`d\le z`$ 为样本，按 $`1/\varphi(d)`$ 加权。总权重 $`\asymp\log z`$，由 [008 第 3 节](008-divisors.md) 的调和卷积或删去偶因子得到。固定奇平方自由数 $`s`$，被 $`s`$ 整除的概率至多 $`1/\varphi(s)`$，因为写成 $`d=su`$ 后只用了原和的一部分。

称奇素数 $`p`$ 为小阶素数若 $`r_p< p^{2/5}`$。这类素数的 $`\sum(\log p)/p`$ 有限。事实上在 $`[Y,2Y]`$ 中它们整除 $`\prod_{j\le (2Y)^{2/5}}(2^j-1)`$，乘积的对数为 $`O(Y^{4/5})`$。对 $`X\ge3`$ 定义非负量

```math
 B_X(d)=
 \sum_{\substack{p\mid d,\ p\le X\\ r_p< p^{2/5}}}\log p+
 \sum_{\substack{p< q\le X\\pq\mid d}}\log (p-1,q-1).
```

后一个对数取最大公因数。只要 $`e\mid d`$ 且 $`e\le X`$，就有

```math
 \log r_e\ge\tfrac25\log e-B_X(d).
```

因为 $`r_e`$ 是各素数阶的最小公倍数，乘积到最小公倍数的损失至多为两两公因子的乘积。这一点逐素数幂按重数 $`a`$ 看，只需 $`a-1\le\binom a2`$。

一致有 $`\mathbb E B_X\ll(1+\log\log X)^2`$。第一项已处理。为估计第二项，对整数 $`m\ge2`$ 用

```math
 \sum_{\substack{p\le X\\p\equiv1\bmod m}}\frac1{p-1}
 \ll (1+\log\log X)m^{-3/4}.
```

至 $`\exp(m^{1/4})`$ 按全部整数 $`1+jm`$ 求和即可。更高处有 $`m\le\log^4 x`$，用 [001](001-multiples-of-six.md) 同一 Siegel–Walfisz 输入分部求和，主项至多 $`O((1+\log\log X)/\varphi(m))`$，误差由任意对数节省吸收。展开公因子的对数为 $`\sum_{m\mid p-1,\ m\mid q-1}\Lambda(m)`$，利用 $`pq\mid d`$ 的概率界和 $`\sum_m\Lambda(m)m^{-3/2}<\infty`$ 即得所述期望。

令 $`X_j=\exp(2^{j+1})`$。只要某个约数在 $`2^j<\log e\le2^{j+1}`$ 内不满足 (2)，就有 $`B_{X_j}(d)>2^j/5`$。所有 $`j\ge J`$ 的总失败概率至多 $`O(\sum_{j\ge J}(1+j)^2 2^{-j})`$。取固定大 $`J`$，至少保留一半总权重，$`D_0=\exp(2^J)`$ 即可。

## 3. 平方后出现哪些分母

沿用 [022](022-cyclic-split.md) 的实函数 $`v_d(x)=\mu(d)c_d(x)/\varphi(d)`$，$`c_d`$ 为 Ramanujan 和。取

```math
 V(x)=\sum_{d\in\mathcal D}v_d(x),\qquad
 G=\sum_{d\in\mathcal D}1/\varphi(d).
```

若 $`x`$ 不被任何 $`\le z`$ 的奇素数整除，则 $`V(x)=G`$。由 $`v_p`$ 的两个取值 $`-1,1/(p-1)`$，

```math
 v_p^2=\frac1{p-1}-\frac{p-2}{p-1}v_p,\qquad
 V^2=\sum_{e\le z^2} b_e v_e,\qquad
 |b_e|\ll 3^{\omega(e)}\log z.\qquad (3)
```

只取奇平方自由 $`e`$。为核对系数，给定 $`d,d'\in\mathcal D`$，将独有的因子分别记为 $`a,b`$。公共因子分为留下 $`v_p`$ 的 $`j`$ 和取常数的 $`s`$，于是 $`e=abj`$，系数绝对值至多 $`1/\varphi(s)`$。给定 $`e`$ 有至多 $`3^{\omega(e)}`$ 种分配，$`s\le z`$。常数项恰为 $`G`$。

若 $`b_e\ne0`$ 且 $`e>D_0^2`$，$`aj,b`$ 中至少一个不小于 $`\sqrt e`$，并且分别整除 $`d,d'`$。由 (2)，该因子的阶至少 $`e^{1/10}`$，且整除 $`r_e`$。于是

```math
 b_e\ne0,\quad e>D_0^2\quad\Longrightarrow\quad r_e\ge e^{1/10}.
```

不要求整个区间的合数都有大阶。

## 4. 固定步数后的终点

取 $`z=L^{1/8}`$，令 $`X_i`$ 独立均匀分布于 $`\{\pm2^j:1\le j\le L\}`$。存在固定正偶数 $`m`$，使对任意整数 $`u`$ 都有

```math
 \Pr\left(u+\sum_{i=1}^m X_i\quad
 \text{不被任何不超过 }z\text{ 的奇素数整除}\right)
 \ll\frac1{\log L}.\qquad (4)
```

使用 [Bourgain 2007，第 351 页，推论 3 后的说明 (2) 及式 (1)](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.01.019.pdf#page=3) 所述的一般模数子群指数和定理。这里需要任意合数模数，仅用两个素因子的版本不够。具体取模 $`e`$ 的单位群中由 2 生成的子群，大小 $`r_e\ge e^{1/10}>e^{1/11}`$。于是存在绝对 $`\delta>0`$，对每个单位频率 $`a`$，

```math
 \left|\frac1{r_e}\sum_{j=1}^{r_e}\exp(2\pi\mathrm i a2^j/e)\right|
 \ll e^{-\delta}.
```

这里右侧的 $`e`$ 仍为整数模数。将 $`L`$ 个指数拆为完整周期和余段，再对符号求平均。由于 $`e\le L^{1/4}`$，余段代价 $`r_e/L\le e^{-3}`$。缩小 $`\delta`$ 后，每步的 Fourier 系数仍为 $`O(e^{-\delta})`$。取固定偶数 $`m`$ 使 $`m\delta>3`$。对 $`Y=u+\sum_i X_i`$，每个 $`b_e\ne0`$ 且 $`e>D_0^2`$ 的分母都满足

```math
 |\mathbb E v_e(Y)|\ll_m e^{-3}.
```

这是因为 $`v_e`$ 是单位频率的平均乘一个符号，平移只改变相位。小分母用 $`|v_e|\le1`$。由 (3) 和 $`\sum_e 3^{\omega(e)}/e^3<\infty`$，得 $`\mathbb E V(Y)^2\ll\log z`$。在 (4) 的事件上平方恒为 $`G^2\gg\log^2 z`$，故得所需上界。

## 5. 从行和到题面算子

从任意 $`p\in P`$ 出发，做 $`x\mapsto n-x+X_i`$。若有一次离开 $`P`$ 就停止，则 $`A^m`$ 的行和等于走满 $`m`$ 步的概率。去掉中间条件，偶数步终点与 $`p+\sum_i X_i`$ 同分布，因为交替出现的负号不改变分布。终点若在 $`P`$，必满足 (4) 的条件。故 $`A^m`$ 行和一致为 $`O(1/h)`$。对实特征向量中绝对值最大的坐标应用行和界，得 $`|\lambda|^m\ll1/h`$。这证明 (1) 的第一式，取 $`\eta=1/m`$。

全圆乘子 $`1-K_n`$ 对应 $`C-A`$。主弧部分的算子范数由 [104 式 (2)](104-pair-cost.md) 至多 $`H^{-1+o(1)}`$，截平部分由 Parseval 至多 $`\tau_n`$。对称矩阵的范数由绝对二次型控制，得到 (1) 的第二式。

于是 104 的改权公式可加强为

```math
 \frac{J_b-J_w}n=
 \frac{R_b(n)-R_w(n)}n+
 O\left(H^{-1/2+o(1)}\sqrt v+h^{-\eta}v\right).
```

线性项用 104 第 3 节，二次项直接用 (1)。对有界的归一化平方改变量 $`v`$，所有移位、主弧与截平的变化合计趋零。若把 $`b`$ 直接取零，$`v\sim H`$，不能再用这个推论。

## 6. 核验范围

[PowerSieve.lean](../lean/PowerSieve.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。

| 定理 | 核验内容 |
| --- | --- |
| BOC.PowerSieve.factor、BOC.PowerSieve.splitOrder | 局部平方恒等式及两部分阶下界的整数幂运算 |
| BOC.PowerSieve.losses、BOC.PowerSieve.sieve | 有限非负权重的阈值估计与筛平方上界 |
| BOC.PowerSieve.rowBound | 最大坐标处由行和控制特征值的幂 |

分母选择、完整游走和矩阵估计是纸面推导，Bourgain 的子群定理未在本地形式化。下一步考察真实素数权在 $`F`$ 的接近零的特征值上占有多少质量，尤其是绝对值约为 $`1/H`$ 的部分。
