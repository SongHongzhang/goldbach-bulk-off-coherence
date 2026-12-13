# 004 · 主弧截尾在中心和移位上有什么区别

2026-12-14 · [题面](../README.md) · [主弧计算](001-multiples-of-six.md) · [换权](003-energy.md) · [Lean 辅助引理](../lean/Tail.lean)

**纸面结果。** 沿用 001 的固定素数截断、固定弧集和移位平均 $`A`$。对正偶数 $`m`$ 写

```math
\mathfrak S(m)=2C\prod_{p\mid m,\ p>2}\frac{p-1}{p-2},
\qquad C=\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right).
```

对每个充分大的偶数 $`n`$，有以下一致估计。

```math
M(n)/n\le \mathfrak S(n)+o(1),\qquad
AM/n=A\mathfrak S+o(1).
```

第一个估计只有上界。沿素数连乘积，左边可比右边小至少常数倍的 $`\log\log n`$。第二个估计是等式，而且右边可以用一个与截断无关的周期函数序列一致逼近。

## 1. 移位平均的具体极限形式

本节 $`d`$ 遍历奇平方自由数。设 $`G_d`$ 为模 $`d`$ 的单位群中由 $`2,-1`$ 生成的子群，$`r_d`$ 为 2 的阶，$`f(d)=\prod_{p\mid d}1/(p-2)`$。令

```math
\rho_d(n)=\frac{\mathbf 1_{n\bmod d\in G_d}}{|G_d|},
\qquad
P(n)=2C\sum_d f(d)\rho_d(n).
```

约定 $`d=1`$ 时 $`\rho_1(n)=r_1=1`$。遍历 $`j`$ 的一个完整周期并同时取正负号时，$`\pm2^j`$ 在 $`G_d`$ 上均匀分布。因此 $`d\mid n\pm 2^j`$ 的实际频率与 $`\rho_d(n)`$ 之差至多 $`1/L`$。由 [001 第 4 节](001-multiples-of-six.md) 已知排除 3 时 $`\sum f(d)/r_d`$ 收敛。把 $`3d`$ 与 $`d`$ 配对，因 $`f(3d)=f(d)`$ 且 $`r_{3d}\ge r_d`$ 对 $`3\nmid d`$ 成立，允许 3 后仍收敛。于是 $`P`$ 是有限周期和的一致极限。

对 $`AM/n`$ 使用 001 的非负除数展开。固定有限多个 $`d`$，系数逐项趋于 $`2C f(d)`$。其余 $`d>Y`$ 的平均贡献至多为

```math
4\sum_{d>Y}\frac{f(d)}{r_d}+\frac4L\sum_{d\le Q}f(d)+o(1).
```

由 $`\sum_{d\le X} f(d)\ll 1+\log X`$，先让 $`n`$ 再让 $`Y`$ 趋于无穷，得到 $`AM/n=P(n)+o(1)`$。

对 $`A\mathfrak S`$ 的展开，先把除数截到 $`Z=\exp(\sqrt H)`$，其中 $`H=\log n`$，$`h=1+\log H`$。对 $`|m-n|\le\sqrt n`$，有

```math
\sum_{d\mid m} f(d)\ll h,\qquad
\sum_{d\mid m}f(d)\log d
=\left(\sum_{d\mid m}f(d)\right)\sum_{p\mid m,\ p>2}\frac{\log p}{p-1}\ll h^2.
```

第一式由 [003 第 2 节](003-energy.md) 的欧拉乘积上界得到，局部因子之比形成收敛乘积。第二式中 $`p\le H`$ 用同节阶乘估计，较大素数用 $`\sum_{p\mid m}\log p\le\log m`$。超过 $`Z`$ 的贡献为 $`O(h^2/\sqrt H)=o(1)`$，周期计数的总余项为 $`O((1+\log Z)/L)=o(1)`$。因此 $`A\mathfrak S=P(n)+o(1)`$。

## 2. 中心主弧的边界误差

从这里起允许偶除数。记 $`w(d)=\mu^2(d)/\varphi(d)`$，$`W=\sum_{d\mid n}w(d)`$，并设

```math
B_n(x)=\sum_{b\le x,\ (b,n)=1}\frac{\mu(b)}{\varphi(b)^2}T(x/b),\qquad
B_n^*=\prod_{p\nmid n}\left(1-\frac1{(p-1)^2}\right).
```

这里 $`T`$ 是 001 中的截断 sinc 平方积分。将平方自由分母 $`q`$ 唯一写成 $`q=db`$，其中 $`d=(q,n)`$。由 $`c_q(n)=\varphi(d)\mu(b)`$ 和欧拉乘积，

```math
M(n)/n=\sum_{d\mid n,\ d\le Q} w(d) B_n(Q/d)+o(1),
\qquad \mathfrak S(n)=WB_n^*.
```

对 $`x\ge1`$ 有 $`|B_n(x)-B_n^*|\ll x^{-1/2}`$。这是因为 $`1-T(y)\ll 1/y`$ 对 $`y\ge1`$ 成立，把 $`b>x`$ 也用 $`(b/x)^{1/2}`$ 控制即可，所需级数 $`\sum_b\mu^2(b)\sqrt b/\varphi(b)^2`$ 由欧拉乘积收敛。定义

```math
E=\sum_{d\mid n,\ d\le Q} w(d)\sqrt{d/Q},
\qquad U=\sum_{d\mid n,\ d>Q}w(d).
```

因 $`B_n^*\ge C`$，存在绝对常数 $`K`$ 使得

```math
M(n)/n-\mathfrak S(n)\le KE-CU+o(1).
```

## 3. 若边界误差不小，正尾项必大

先证三个估计。记 $`F(X)=\sum_{d\le X}w(d)\sqrt{d/X}`$。

1. $`F(X)\ll1`$ 对 $`X\ge1`$ 一致成立。将 $`w(d)`$ 以 $`1/\varphi(d)`$ 控制，展开 $`d/\varphi(d)=\sum_{k\mid d}w(k)`$，内和用 $`\sum_{j\le X/k}j^{-1/2}\le 2\sqrt{X/k}`$，结果至多 $`2\sum_k w(k)/k`$。特别地 $`E\ll1`$。
2. $`E\log Q\ll1+W`$。把 $`\log Q`$ 分成 $`\log(Q/d)`$ 与 $`\log d`$。前一部分由 $`y^{1/2}\log(1/y)\ll y^{1/4}`$ 和上一步相同的求和控制。后一部分按 $`p\mid d`$ 展开，写 $`d=pe`$，得到上界

```math
\sum_{e\mid n,\ e\le Q}w(e)\sum_{p\le Q/e}\frac{\log p}{p-1}\sqrt{\frac{p}{Q/e}}\ll W.
```

内和由切比雪夫上界分段求和得到。这里去掉了 $`p\mid n`$ 和 $`p\nmid e`$ 限制。

3. 反过来先对 $`p`$ 求外和，同一 $`\log d`$ 部分至多为 $`\sum_{p\mid n,\ p\le Q}(\log p)F(Q/p)/(p-1)`$。由 003 的阶乘估计，对任意固定 $`0<a<1`$ 有

```math
E\ll \frac{1}{\log Q}+a+\sum_{p\mid n,\ p>Q^a,\ p\le Q}\frac{1}{p-1}.
```

隐常数与 $`a`$ 无关。

现在固定 $`\delta>0`$，只考虑 $`E\ge\delta`$ 的情形。由第 2 点，$`W\gg_\delta\log Q`$。由第 3 点，选定足够小的 $`a=a(\delta)>0`$ 后，在 $`Q^a<p\le Q`$ 且 $`p\mid n`$ 的集合上，权 $`1/(p-1)`$ 之和至少为某个 $`c_\delta>0`$。它也至多为 $`O(1/a)`$，因为 $`\log p>a\log Q`$。每个单项均趋于零。

取固定整数 $`k>1/a`$。从该集合依次选取 $`k`$ 个不同的素数，每一步剩余权重至少为 $`c_\delta/2`$。无序乘积的总权至少为 $`(c_\delta/2)^k/k!`$，而每一个乘积都超过 $`Q`$。还可以自由乘上集合外的平方自由因子，只要它们整除 $`n`$。这些因子的总权为 $`W`$ 除以所选集合的欧拉乘积，后者至多为 $`\exp(O(1/a))`$。唯一分解保证没有重复。故

```math
U\gg_\delta W\gg_\delta\log Q.
```

这就证明了中心的单侧界。若 $`E<\delta`$，误差最多为 $`K\delta+o(1)`$。若 $`E\ge\delta`$，有界的 $`KE`$ 最终被 $`CU`$ 超过。最后让 $`\delta`$ 趋于零。

## 4. 为什么无法一致地写成等号

取 $`n=\prod_{p\le y}p`$。由素数定理，$`\log n\sim y`$，$`Q\asymp y^2`$。在 $`y^{3/4}<p\le y`$ 中，$`\sum 1/(p-1)\to\log(4/3)`$，这由素数定理和分部求和得到。任取其中三个不同素数，乘积均超过 $`Q`$。同上可得 $`U\gg W`$，且 $`W\ge\sum_{j\le y}1/j`$。因此

```math
\mathfrak S(n)-M(n)/n\gg\log y.
```

若在中心直接补全奇异级数，会对这族 $`n`$ 提出更高的要求。

## 5. 一个纯计数的充分条件

令 $`N(m)`$ 为 003 中的有序素数对数目，仍只用 $`P_n`$。固定 $`n`$，定义 $`D_n(m)=H^2N(m)-n\mathfrak S(m)`$。由 001 的截断估计、003 的全圆配对估计和上面的主弧比较，

```math
J_w\ge D_n(n)-AD_n-o(n).
```

因此只要存在固定 $`\eta>0`$，使每个充分大的偶数都满足 $`D_n(n)-AD_n\ge(-1/1152+\eta)n`$，便能推出原题。这个算术不等式尚未证明。若要保留中心截尾带来的余量，应回到第 2 节的精确有限主项。

[Lean 文件](../lean/Tail.lean) 中 BOC.absorb 核验第 3 节最后的极限推理，BOC.unused 给出删掉有限个候选后的剩余权重界，BOC.sufficient 核验有误差余量时的最终代数组合。它们保留所需输入为假设。大筛、主弧公式、周期平均和正尾项估计仍为纸面证明。
