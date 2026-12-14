# 178 · 一端精确限为素数仍可漏掉中心

2026-12-15 · [题面](../README.md) · [上篇](177-half-mask.md) · [Lean](../lean/PairMask.lean)

[177](177-half-mask.md) 的改权可由一个很短的测试发现。在短半边上把第一端精确限为大素数，对端只取常数 1，就能看到被删掉的质量。这里让符号同时依赖两个互补位置，使两种朝向的单端素数测试都看不到这次改动。代价是要在一段偶数中选择中心。

## 1. 结论与量词

令 $`X\le n\le 2X,\ H=\log X,\ h=\log H,\ z=X^{1/h^2}`$。对正整数定义完全乘性函数和依赖中心的非负权

```math
 f(m)=\lambda(m)\mathbf1_{\forall p\mid m,\ p>z},\qquad
 b_n(x)=1-\mathbf1_{x< n/2-\sqrt n} f(x)f(n-x).
```

这里 $`p`$ 只取素数，指示为零时直接定义 $`b_n(x)=1`$。两端用同一列。令 $`v=n+u`$，$`u=0`$ 或 $`\pm2^j`$，$`1\le j\le L_n`$。对 $`x+y=v`$，记 $`E(x,y)=b_n(x)b_n(y)-1`$。对任意固定 $`A,C,R>0`$，存在 $`B`$ 使得除至多 $`O(XH^{-R})`$ 个偶数外，以下结果对所有题面移位、任意区间 $`I\subset(0,v)`$ 同时成立。求和只取正整数。

**双侧测试。** 对 $`D,Q\le\sqrt X/H^B`$ 有

```math
 \sum_{d\le D,\ q\le Q}\tau(dq)^C
 \left|\sum_{\substack{x+y=v,\ x\in I\\d\mid x,\ q\mid y}} E(x,y)\right|
 \ll XH^{-A} .\qquad (1)
```

故连每对 $`(d,q)`$ 的系数都可独立选择。这里 $`\tau`$ 是正除数个数。

**单端素数测试。** 写 $`P_*(x)=(\log x)\mathbf1_{x\ {\rm prime}}`$。对 $`Q\le\sqrt X/H^B`$ 有

```math
 \sum_{q\le Q}\tau(q)^C
 \left|\sum_{\substack{x+y=v,\ x\in I\\q\mid y}}
 E(x,y)P_*(x)\right|\ll XH^{-A} .\qquad (2)
```

换端同样成立。题面的截点可并入区间，素数指示可由分部求和得到。**中心 $`u=0`$ 时 (2) 还允许 $`Q\le X^{1-\epsilon}`$，其中 $`0<\epsilon<1`$ 任意固定。**

另一方面，[177 第 2 节](177-half-mask.md) 的总质量误差 $`O(h^6/H)`$ 和每个非中心粗数配对误差 $`O(h^5/H)`$ 均保留，后者对所有 $`0<|v-n|\le\sqrt n`$ 成立。原筛法只用改动位置的禁类，这里小素数全筛，$`\log z\asymp H/h^2`$，且 $`|b_n-1|\le1`$。两个短半边不会相遇，所以

```math
 E(x,y)=(b_n(x)-1)+(b_n(y)-1),\qquad 0\le b_n(x)b_n(y)\le2.
```

在中心，两端都大于 $`z`$ 的素数对只要碰到短半边就被删掉。对 [174](174-rough-pair.md) 的 $`P`$ 或题面高素数权均有 $`F_n(b_nP,b_nP)\ll H^2/\sqrt X`$。第 6 节说明能同时取到原素数配对和主弧基准都很大的中心。

## 2. 消去与改变量

只处理 $`b_n(x)-1`$，第二项交换坐标即可。令 $`r=n-x`$，于是 $`y=r+u`$。先固定 $`x`$ 的区间 $`J\subset[1,2X]`$，把短半边和随 $`n`$ 变化的截点留到第 5 节。求卷积时限制 $`1\le r\le 2X,\ r+u>0`$。

下文任意固定 $`K>0`$ 都可使用如下估计。若 $`X^\epsilon\ll M\le 3X`$，区间 $`J'\subset[1,M]`$，则

```math
 \sup_\alpha\left|\sum_{t\in J'} f(t)e(\alpha t)\right|
 \ll_{\epsilon,K} M H^{-K}. \qquad (3)
```

由 [Davenport 估计，Green 与 Tao 式 (1.3)](https://arxiv.org/pdf/math/0606087#page=2) 及 $`\lambda(t)=\sum_{a^2b=t}\mu(b)`$，对刘维尔函数本身成立。这里 $`a>M^{1/4}`$ 的尾部平凡估计即可，短于 $`M^{3/4}`$ 的前缀也可平凡处理。把小素数互素条件在 $`m=\lceil h^{3/2}\rceil`$ 个因子处截断，得到

```math
 f_0(t)=\sum_{\substack{ls=t,\ l\mid\prod_{p\le z}p\\\omega(l)\le m}}
             \mu(l)\lambda(l)\lambda(s).
```

因为 $`l\le z^m\le X^{2/\sqrt h}`$，代入刘维尔估计后只损失 $`\sum 1/l\ll H`$。截断不同的点数至多 $`M(\sum_{p\le z}1/p)^{m+1}/(m+1)!`$，比 $`MH^{-K}`$ 小任意固定对数幂。用 $`1+\tau(t)`$ 控制大小并作 Cauchy 即得 (3)。

## 3. 双侧联合系数

用二进段 $`d\asymp D,\ q\asymp Q`$，记

```math
 U_d(x)=\mathbf1_{x\in J,\ d\mid x}f(x),\quad
 V_q(r)=\mathbf1_{q\mid r+u} f(r),\quad
 C_W(k)=\sum_t W(t+k)\overline{W(t)} .
```

所有序列在指定范围外补零。令 $`M=2X/d`$，$`W_d(t)=f(t)\mathbf1_{dt\in J}`$。由 (3) 与 Parseval，对任意固定 $`K`$，

```math
 \sum_k |C_{W_d}(k)|^2=\int_0^1|\widehat W_d|^4
 \ll M^3H^{-K},\qquad
 \sum_{0<|k|\le M}\tau(|k|)|C_{W_d}(k)|\ll M^2H^{-K}.
```

第二式先把第一式的指数取大再用 Cauchy。这里 $`\widehat W(\alpha)=\sum_t W(t)e(\alpha t)`$。均方展开为

```math
 \sum_n |(U_d*V_q)(n)|^2
 =\sum_k |f(d)|^2 C_{W_d}(k) C_{V_q}(-dk).
```

完全乘性给出第一因子。零差求和至多 $`O(X^2)`$，因为每对模数只花 $`O(X^2/(DQ))`$。非零差要求 $`q\mid dk`$，模数至多 $`\tau(d)\tau(|k|)`$ 个，且每项 $`|C_{V_q}(-dk)|\ll X/Q`$。所以

```math
 \sum_{d,q}\sum_n |(U_d*V_q)(n)|^2
 \ll X^2+\frac{X^3}{DQ}H^{-K} .\qquad (4)
```

求和限于当前二进段。这个证明允许 $`V_q`$ 在该剩余类上是任意固定有界列，额外的固定对数幂可计入损失。

对 (2) 中改动的是带除数的那一端时，把它记作 $`x`$，用 $`U_d`$ 和 $`V(r)=f(r)P_*(r+u)`$。无需 (4)，由 (3)

```math
 \|U_d*V\|_2\le\|\widehat U_d\|_\infty\|V\|_2
 \ll (X/d)H^{-K}\sqrt X H .
```

乘 $`\tau(d)^C`$ 求和，用三角不等式可到 $`d\le X^{1-\epsilon}`$。中心处改动的是素数端时也能把有除数的一侧换成消去因子，因为此时 $`y=r`$。这时 $`J`$ 留在素数端，$`r`$ 端用全区间。

## 4. 改动的是素数端，且有平移

这是唯一不能直接把完全乘性用在除数一侧的地方。现在 $`U(x)=\mathbf1_{x\in J}f(x)P_*(x)`$ 是大于 $`z`$ 的素数负对数权，$`V_q`$ 同上。需要对任意给定 $`K`$ 有

```math
 \sum_{q\asymp Q}\int_0^1|\widehat U|^2|\widehat V_q|^2
 \ll \frac{X^3}{Q}H^{-K}. \qquad (5)
```

选辅助主弧 $`\mathcal A`$，分母 $`b\le H^T`$、半宽 $`2H^T/X`$，$`T`$ 取充分大。这是均方证明中可调的分割，不改变题面主弧。对其补集由 [Vinogradov–Vaughan 估计](https://www.math.columbia.edu/~avizeff/additive/talk_17.pdf#page=7) 可使 $`\sup|\widehat U|\ll XH^{-N}`$，$`N`$ 预先给定。具体地，Dirichlet 逼近给出 $`H^T< b\le X/H^T`$ 且误差至多 $`1/b^2`$，任意前缀的 Mangoldt 和受

```math
 (X/\sqrt b+X^{4/5}+\sqrt{Xb})H^4
```

控制。去掉素数幂及 $`z`$ 以下部分只花 $`O((\sqrt X+z)H^2)`$。因此

```math
 c(k)=\int_{\mathcal A^c}|\widehat U(\alpha)|^2 e(-k\alpha)\,d\alpha
 \quad\Longrightarrow\quad
 \sum_k |c(k)|^2\ll X^3 H^{2-2N}.
```

展开 $`|\widehat V_q|^2`$，零差贡献 $`O(X^2H^2)`$。对非零差只需 $`q\mid k`$，故贡献至多

```math
 \ll\frac XQ\sum_{0<|k|\le 2X}\tau(|k|)|c(k)|
 \ll\frac{X^3}{Q}H^{-K}
```

只要先取 $`N`$ 充分大。零差也在预算内。

在 $`\alpha=a/b+\beta\in\mathcal A`$，对任意预先指定的 $`N'`$，取 $`B`$ 足够大后有

```math
 \sum_{q\asymp Q}|\widehat V_q(\alpha)|\ll XH^{-N'} .\qquad (6)
```

偶 $`q`$ 无贡献，因为 $`u`$ 偶而 $`f(r)\ne0`$ 要求 $`r`$ 奇。奇 $`q`$ 有 $`(u,q)=1`$。模 $`b`$ 分类只需取单位类，因为 $`b< z`$，和 $`r\equiv-u\bmod q`$ 合并为模 $`[q,b]`$ 的单位类或无解。对同一个合并模数 $`l`$ 至多有 $`\tau(l)`$ 个 $`q`$。先剔除非单位类，再把 $`f`$ 换成第 2 节的 $`f_0`$。总截断误差用例外集上 $`(1+\tau(r))\tau(r+u)`$ 的和控制，因 $`r+u>0`$，固定阶除数矩足够。

对 $`f_0`$ 应用 [177 式 (5)](177-half-mask.md) 的刘维尔卷积分布估计。短因子 $`\le X^{2/\sqrt h}`$，合并模数 $`\le 2QH^T`$，取 $`B`$ 大于其中要求的对数损失再加 $`T+2`$。分剩余类和分部求和分别损失至多 $`b`$ 和 $`1+O(X|\beta|)`$，均可预留。分部求和时先把模数绝对和放在积分内，只需共同截点的分布估计。于是 (6) 成立。再乘 $`\max_q|\widehat V_q|\ll X/Q`$ 及 $`\int|\widehat U|^2\ll XH^2`$ 就证明了 (5)。

## 5. 同时性

对实际区间用步长 $`\le XH^{-G}`$ 的整数网格逼近两个端点。每个端点的误差至多

```math
 \ll H \sum_{x\ {\rm near\ endpoint}}\tau(x)^{C+1}\tau(v-x)^{C+1}
 \ll XH^{-G/2+O_C(1)}
```

由 Cauchy 及四次幂的相应除数矩得到。只在正整数范围内调整区间。先选 $`G`$ 使之足够小。网格区间 $`O(H^{2G})`$ 个，所有待测移位合计 $`O(H)`$ 个。

在 (4) 上用 Cauchy，段内绝对和加权后平方的损失至多 $`DQ H^{O_C(1)}`$，因此均方至多

```math
 (DQ X^2+X^3 H^{-K})H^{O_C(1)} .
```

在 (5) 上损失 $`QH^{O_C(1)}`$，也足够。合并二进段时至多 $`O(H^2)`$ 段，二范数用三角不等式。故先指定均方目标 $`X^3H^{-2A-R-2G-4}`$，再依次取足够大的 $`K,N,T,N',B`$，利用 $`DQ\le X/H^{2B}`$ 即可。Chebyshev 不等式和上述并集界给出 (1)、(2)。系数可以在看过中心和区间以后再选。

## 6. 在好集合里选出大中心

固定 $`W=\prod_{p\le w}p`$，先固定 $`w`$ 再令 $`X`$ 增大。对 $`W\mid n`$，[001 第 2 节](001-multiples-of-six.md) 的非负展开只保留 $`W`$ 的奇因子，得

```math
 M_n(n)/n\ge 2C_2\prod_{2< p\le w}\left(1+\frac1{p-2}\right)-o_w(1),
 \qquad C_2=\prod_{p>2}(1-(p-1)^{-2}).
```

为同时得到真实配对，取两个素数均在 $`[0.55X,0.9X]`$ 内并且模 $`W`$ 互补。由固定模数素数定理，各单位类的素数个数为 $`(0.35+o_w(1))X/(H\varphi(W))`$。每个有序配对贡献 $`\ge H^2/(2X)`$，所以

```math
 \sum_{\substack{X\le n\le 2X\\W\mid n}}F_n(P,P)
 \ \ge\ (0.35^2/2+o_w(1))X/\varphi(W).
```

去掉例外集合时取 $`R\ge4`$，用平凡界 $`O(H^2)`$ 即只损失 $`o_w(X)`$。剩下的倍数中可取 $`F_n(P,P)\gg W/\varphi(W)`$。两条下界均随 $`w`$ 无界。对每个固定目标高度可以在所有充分大的二进段中选点，也可对高度作对角选取。

由 [176 式 (1)](176-twin-rough.md)、[177 第 3 节](177-half-mask.md)，同一列改权后的分组比较量 $`Z_b\le O(H^2/\sqrt X+(d_1+1/H)(d_2+1/H))`$。移位奇异级数平均仍有界。故即使补充 (1)、(2)，这些信息仍不能在该模型类中保证中心下界。这里选择了依赖中心的权，且只要求几乎所有中心满足测试。结论没有否定真实素数列的逐偶数下界。

## 核验范围

[PairMask.lean](../lean/PairMask.lean) 的 `prime`、`signed`、`equalSum`、`collision`、`collect`、`removeGrid` 已在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 上通过严格核验，仅用标准三公理范围内的公理。它们核验了改权取值、按和数展开平方、差值整除、按可能模数个数估计总和及端点误差合并。指数和、积分、分布、筛法及渐近推论均为纸面论证。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/PairMask.lean
```
