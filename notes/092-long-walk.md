# 092 · 从次弧下界到每个充分大偶数的素数表示

2026-12-14 · [题面](../README.md) · [Lean](../lean/LongWalk.lean)

**条件推论。** 若题面下界成立，则每个充分大的偶数 $`n`$ 至少有

```math
 \frac{1.02\,n}{\log^2 n}
```

个有序表示 $`n=p+p'`$，其中 $`p,p'\in P_n`$。这去掉了 [089](089-four-steps.md) 对小素因子的要求。下文只证明从题面下界到计数下界的方向，题面下界本身仍然开放。

**无条件部分。** 设 $`X`$ 在 $`\{\pm2^j:1\le j\le L_n\}`$ 上均匀分布，取独立副本 $`X_i`$，令 $`V_r=n+\sum_{i=1}^r X_i`$。用 $`R_n(m)`$ 表示 $`P_n`$ 内和为 $`m`$ 的有序素数对的对数加权和，$`M_n(m)`$ 表示同一频率下的题面主弧系数。置

```math
 d_n(m)=\frac{M_n(m)-R_n(m)}n,\qquad \kappa=39/40 .
```

对每个固定整数 $`r\ge2`$，有以下纸面估计

```math
 |\mathbb E d_n(V_r)|\le41\kappa^{r-2}+o_r(1).
 \qquad (1)
```

例如 $`r=280`$ 时右侧最终小于 $`0.036`$。第 1 节估计宽弧，第 2、3 节估计宽弧之外，最后才使用题设下界。

## 1. 一次随机移位足以去掉宽弧中的零点项

沿用 [091](091-wide-spectrum.md) 的 $`H,h,k,P,\mathcal W`$ 和零点表。固定 $`r\ge1`$，简记 $`V=V_r`$、$`L=L_n`$。证明

```math
 \frac1n\int_{\mathcal W} K_n(\alpha)^r S_n(\alpha)^2 e(-n\alpha)\,d\alpha
 =\mathbb E\,M_n(V)/n+o_r(1).
 \qquad (2)
```

因为 $`\mathbb E e(-V\alpha)=e(-n\alpha)K_n(\alpha)^r`$，只需在 091 式 (1) 中取期望，并乘上 $`V/n`$。每个落点都是偶数，且 $`|V-n|\le r\sqrt n`$。下文固定前 $`r-1`$ 步，只对最后一步取平均。

先看表里出现的零点。其导子 $`d`$ 的奇数部分 $`d_o`$ 一致趋向无穷。为说明这一点，假设沿某个序列 $`d_o`$ 有界。

- 若 $`d`$ 有界，则由 [068 第 3 节](068-conductor-blocks.md) 所用的 Page 无零点区，至多可能留下一个实零点。有限个固定特征的实零点与 1 的距离有正下界，最终也被排除。
- 若 $`d`$ 趋于无穷，则因实本原特征有 $`d\le8d_o`$，这里只需考虑非实特征。若 $`d_o>1`$，在 [Chang 定理 10](https://math.ucr.edu/~mcc/paper/143%20Char060114.pdf#page=4) 中取高度 $`2h^{24}`$。最大素因子及根基有界，根基至少为 3。其三个宽度因子分别 $`\gg1`$、$`\gg1/h`$、$`\gg H^{-9/10}`$，均远大于 $`22k/H`$。
- 若 $`d`$ 为纯二次幂，先在 $`d\le h^{25}`$ 用同一 Page 估计排除非实特征。其余情形由 [Banks–Shparlinski 定理 3.2](https://arxiv.org/pdf/1605.07553#page=6) 取 $`C=1`$，根基固定为 2，唯一的指数趋于无穷，高度低于 $`d`$，宽度 $`\gg H^{-2/3}h^{-1/3}`$ 足够。

现在对至少一端是零点的配对，取这一端的导子为 $`d`$，两导子最小公倍数为 $`D`$，置 $`b=D/(D,V)`$、$`W(v)=v/\varphi(v)`$。由 [065 式 (5)](065-unit-average.md) 和 [057 第 1 节](057-lifted-pairs.md) 的绝对欧拉乘积，

```math
 \sum_{q\le P}|C_q(\chi,\psi;V)|
 \ll W(DV)\frac{\sqrt b}{\varphi(b)}
 \le W(V) W(b)^2 b^{-1/2}\ll W(V)b^{-1/3}.
 \qquad (3)
```

这里用到 $`D\mid bV`$，以及非零时乘积特征的导子整除 $`b`$。保留 $`W(V)`$ 方便处理增长很慢的奇部。

由 [045 式 (4)](045-bias-criterion.md) 的证明，$`\mathbb E W(V)^2\ll_r1`$。该证明对最后一步的起点在 $`n+O_r(\sqrt n)`$ 内一致成立，周期计数仍用 $`L`$。固定 $`B_0>1`$。在 $`b>B_0`$ 上，(3) 的平均至多 $`O_r(B_0^{-1/3})`$。对于同一符号下两个满足 $`b\le B_0`$ 的指数 $`i< j`$，奇数 $`d_o`$ 整除两次落点之差乘以两个 $`b`$ 的积，故

```math
 d_o\le B_0^2(2^{j-i}-1).
```

因此 $`\Pr(b\le B_0)=o(1)`$，在所有相关配对上一致。用 Cauchy，再令 $`B_0`$ 趋于无穷，得到 (3) 的平均为 $`o(1)`$。091 的单端权和有界，Beta 因子也一致有界，故全部含零点项的平均为 $`o(1)`$。

最后的极点自配对给出截到 $`P`$ 的奇异级数。按 065 式 (7)，其尾至多为 $`O(hP^{-1/h})=o(1)`$。由 045 第 3 节，在最后一步上 $`\mathbb E |M_n(V)/n-\mathfrak S(V)|\ll_r1/h`$。因 $`V/n=1+O_r(n^{-1/2})`$，这就证明了 (2)。

## 2. 留下两个余弦因子的成本

证明

```math
 \int_0^1 K_n(\alpha)^2 |S_n(\alpha)|^2\,d\alpha\le41n
 \qquad (4)
```

对所有充分大的 $`n`$ 成立。取两个独立步长 $`X,Y`$，令 $`U=X-Y`$。左边等于加权素数差计数 $`C(U)`$ 的期望，其中

```math
 C(u)=\sum_{\substack{p,p'\in P_n\\p-p'=u}}\log p\log p'.
```

$`U=0`$ 的概率为 $`1/(2L)`$。由素数定理 $`C(0)\le(1+o(1))nH`$，故对角项至多为 $`(\log 2+o(1))n`$。

对非零偶差 $`u`$，取 $`Z=\lfloor\sqrt n/H\rfloor`$，先删掉任一端不超过 $`Z`$ 的配对，损失至多 $`2ZH^2=o(n)`$。剩下第一坐标的集合记为 $`\mathcal X`$。每个素数 $`p\le Z`$ 禁止模 $`p`$ 的 $`0,u`$ 两类，重合时只算一次，记禁止数为 $`\nu_p`$。由 [003 第 2 节](003-energy.md) 的局部傅里叶下界和[加法大筛定理 1](https://www.renyi.hu/~gharcos/large_sieve.pdf#page=1)，有

```math
 |\mathcal X|G\le n+Z^2,\qquad
 G=\sum_{d\le Z}\mu(d)^2\prod_{p\mid d}\frac{\nu_p}{p-\nu_p}.
```

这里所有既约频率至少相隔 $`Z^{-2}`$。将一个双重调和和按 $`d=\prod_{p\mid ab}p`$ 分组，有

```math
 G\ge\sum_{\substack{ab\le Z\\(b,u)=1}}\frac1{ab}.
```

确实，分组后去掉 $`ab\le Z`$ 但保留 $`d\le Z`$。若 $`p\mid u`$，右边局部正次幂和为 $`1/(p-1)`$。若 $`p\nmid u`$，则 $`p>2`$，局部和为 $`(2p-1)/(p-1)^2\le2/(p-2)`$。再把任意 $`b`$ 中只含 $`u`$ 的素因子的部分剥出，得

```math
 W(|u|)G\ge\sum_{ab\le Z}\frac1{ab}
 \ge \sum_{a\le Z}\frac{\log(Z/a)}a
 \ge\frac12\log^2 Z .
```

最后一步比较递减函数的积分。所以一致有

```math
 C(u)\le (8+o(1))n W(|u|).
 \qquad (5)
```

## 3. 先去掉碰撞，再计算整除概率

对奇数 $`d>1`$，令 $`a_d`$ 为满足 $`2^{a_d}\equiv\pm1\bmod d`$ 的最小正指数，$`r_d`$ 为 2 的阶。固定 $`X`$。若 $`d\mid U`$，则 $`Y`$ 的指数与 $`X`$ 的指数模 $`a_d`$ 相同，且每个指数只有一个合格的符号。去掉 $`U=0`$ 恰好删去原指数。因此

```math
 \Pr(d\mid U,\ U\ne0\mid X)
 \le\frac{\lceil L/a_d\rceil-1}{2L}
 \le\frac1{2a_d}\le\frac1{r_d}.
```

此式没有每个除数各付一次的 $`1/L`$ 误差。对 $`d=1`$ 取 $`r_1=1`$。将 $`W`$ 展开为平方自由除数和，2 和 3 的因子至多合计为 3，故

```math
 \mathbb E\big[\mathbf1_{U\ne0} W(|U|)\big]
 \le 3\sum_{(d,6)=1}\frac{\mu(d)^2}{\varphi(d)r_d}
 \le 3\sum_{\substack{(d,6)=1}}\frac{\mu(d)^2}{r_d}
       \prod_{p\mid d}\frac1{p-2}
 <5.
```

左边只在非零差上求和。末步是 [001 第 4 节](001-multiples-of-six.md) 的乘法阶级数界。结合 (5) 和对角项，由 $`40+\log 2<41`$ 得 (4)。

在题面次弧上，$`-n\mathbb E d_n(V_r)`$ 等于 $`K_n^r S_n^2 e(-n\alpha)`$ 的积分实部。题面主弧包含在 $`\mathcal W`$ 中，因此 (2) 说明宽弧与题面主弧之差只贡献 $`o_r(n)`$。其余区域在 $`|K_n|>\kappa`$ 时用 [090 式 (1)](090-windows.md)，在 $`|K_n|\le\kappa`$ 时用 (4) 乘以 $`\kappa^{r-2}`$。由此证明 (1)。

## 4. 在 280 步内检验原题

写 $`J(m)`$ 为偶数 $`m`$ 自己的题面积分实部。令 $`A`$ 表示按 $`X`$ 走一步的平均。对于 $`m=n+O(\sqrt n)`$，有

```math
 J(m)/m=Ad_n(m)-d_n(m)+o(1).
 \qquad (6)
```

这里允许任意固定的距离常数。按 [089 式 (2)](089-four-steps.md) 展开。将素数范围统一为 $`P_n`$，每个系数至多改动 $`O(\sqrt n)`$ 对，每对至多 $`O(H^2)`$。001 中的主弧相位误差只多一个固定倍数，由 [056 第 3 节](056-progression-spread.md) 改用 $`Q_n`$ 的代价为 $`O(h/H)`$。归一化分母可由 $`m`$ 换成 $`n`$。所有归一化系数为 $`O(h)`$，故 $`|L_m-L_n|\le1`$ 只影响 $`O(h/H)`$。截断成本由 [007](007-clip.md) 为 $`O(1/H)`$。

设 $`c=1/1152+1/100000`$。只假设从 $`n`$ 出发经 0 至 279 步可达的全部 $`m`$ 都满足 $`J(m)/m\ge-c`$。沿随机路径对 (6) 取期望并相加，由 (1) 得

```math
 d_n(n)\le 280c+\mathbb E d_n(V_{280})+o(1)
 \le 280c+41(39/40)^{278}+o(1).
```

由 001 第 2 节非负展开只取除数 1，并用 089 的有理数核算，有

```math
 \frac{M_n(n)}n\ge 2\prod_{p>2}(1-(p-1)^{-2})-o(1)
 \ge1.31-o(1).
```

由于 $`41(39/40)^{278}<0.036`$，相减后 $`R_n(n)/n>1.02`$ 对充分大的 $`n`$ 成立。每对权不超过 $`H^2`$，得到开头的计数结论。若题面下界成立，上述局部假设自动满足，因为所有可达点至少为 $`n-279\sqrt n`$。

反过来，若上述计数下界在某个充分大的偶数上失败，那么在至多 279 步可达的某个偶数上一定有 $`J(m)/m<-c`$。要据此反驳原题，还需在无界尺度上找到这样的失败。

## 5. 核验范围

[LongWalk.lean](../lean/LongWalk.lean) 经 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 严格核验，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/LongWalk.lean
python -B scripts/order_bound.py
python -B scripts/walk_bound.py
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.LongWalk.excluded | 在长度为 $`L`$ 的整数段中排除指定同余点后的个数界 |
| BOC.LongWalk.localFactor | 双重调和和的局部因子比较 |
| BOC.LongWalk.moment | 余弦幂次的精确有理数界 |
| BOC.LongWalk.budget | 为三处误差各留出 0.001 后的最终计数常数 |

两个脚本分别复核 001 的有限乘法阶上界及 089 的乘积下界等常数。筛法、宽弧公式、移位与渐近合并为纸面推导。仍须控制从中心到第一步的差。长步平均很小，本身无法给出这个差的下界。
