# 337 · 中心禁止类的主弧总量可以无界增长

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightPeak.lean)

[336](336-height-class.md) 的一次禁止总量 $`L_*(n)`$ 是许多小项之和。加入更多禁止素数会放大这个和，却也会压低中心的除数密度。这两个效应的平衡决定最坏情形。

令 $`H=\log n,\ Y=\log H,\ Z=\log Y`$。对于每个固定 $`A>0`$，有

```math
 \boxed{\limsup_{\substack{n\to\infty\\ 2\mid n}}
 \ \max_{\substack{D_0\le H^A\\ D_0\ {\rm odd,\ squarefree}}}
 \frac{L_*(n)}{Z}=\frac{1-\log2}{4}.} \qquad (1)
```

按 336 式 (1)，换成所有禁止类上实际归一化主弧的和，或其绝对值之和，极限不变。下面还要说明，在什么意义下接近最坏的模数必须使用同一段素数。

## 1. 缺失素数要付出的代价

设 $`F=\{p\le Y:p\mid D_0,\ p\nmid n\}`$，$`r=\sum_{p\in F}1/p`$。由 336 的定义和 $`\kappa_1\ll1`$，

```math
 \frac{L_*(n)}{Z}=\kappa_1(n)\sum_{p\in F}\frac{\log p}{p Z}+o(1).
```

事实上 $`p>Y`$ 的未归一化和至多为常数倍的 $`(\log D_0)/Y=O_A(1)`$，其余因子用 $`1/p`$ 代替只需支付收敛的 $`\sum_p(\log p)/(p(p-2))`$，其中限奇素数。

一致有

```math
 \kappa_1(n)\le (1-\log2)\prod_{p\in F}(1-1/p)+o(1).
 \qquad (2)
```

为证此式，令 $`a_F(d)=\mu^2(d)d/\varphi(d)`$，但含有 $`F`$ 中素因子的项置零。仿 [335 第 2 节](335-height-leak.md) 写 $`a_F=1*g_F`$。由该文的局部因子，

```math
 \sum_m\frac{|g_F(m)|}{m}\ll Z,\qquad
 \sum_m\frac{|g_F(m)|\log(2m)}m\ll Z^2 .
```

第一个欧拉乘积只在 $`p\in F`$ 时需付 $`1+1/p`$，其余局部因子为 $`1+O(p^{-2})`$。第二式把对数按素数幂展开，额外因子至多常数倍的 $`1+\sum_{p\le Y}(\log p)/p`$。因此

```math
 \frac1X\sum_{d\le X}a_F(d)=\prod_{p\in F}(1-1/p)
       +O(Z^2/\log X),\quad X\ge 2 .
```

取整和尾部误差用 $`\min(1,m/X)\ll\log(2m)/\log X`$。

再将 $`d\le Q`$ 中含有大于 $`\sqrt Q`$ 的素因子的项扣去。与 335 第 3 节相同，只需减去 $`\sum_{p>\sqrt Q}a_F(p)\sum_{m\le Q/p}a_F(m)`$。在 $`p\le Q\exp(-\sqrt Y)`$ 时上面的平均误差一致趋零，在其余范围到 $`Q`$ 的素数倒数和趋零。故扣后除以 $`Q`$ 就得到 (2) 右边。$`\kappa_1`$ 中其余乘积至多为 1，且大于 $`\sqrt Q\asymp H`$ 又整除 $`n`$ 的素数倒数和为 $`O(1/\log H)`$，得证。

## 2. 为什么在平方根处分开

用一条固定直线就足以控制全部 $`F`$，

```math
 \sum_{p\in F}\frac{\log p}{p Z}
 \le\frac r2+\sum_{\sqrt Y< p\le Y}\frac1p\left(\frac{\log p}Z-\frac12\right)
 =\frac{r+1-\log2}{2}+o(1).
```

最后一步用素数倒数和与 $`\sum_{p\le X}(\log p)/p\sim\log X`$。左侧本身有界，所以 (2) 中的加性误差仍是 $`o(1)`$。用 $`\prod_{p\in F}(1-1/p)\le e^{-r}`$，得到

```math
 \frac{L_*(n)}Z\le (1-\log2)e^{-r}\frac{r+1-\log2}{2}+o(1)
 \le\frac{1-\log2}{4}+o(1).
```

末步由 $`1+x\le e^x`$ 取 $`x=r-\log2`$。若沿某列逼近上界，必有 $`r\to\log2`$，因为此函数仅在那里取最大值且在无穷远处趋零。又上面直线估计的损失恰为

```math
 \sum_{p\in F\mathbin{\triangle}\{p:\sqrt Y< p\le Y\}}
      \frac1p\left|\frac{\log p}Z-\frac12\right|.
```

它必须趋零。故对称差中的素数倒数和也趋零，先去掉 $`|\log p/Z-1/2|<\epsilon`$，再令 $`\epsilon\to0`$ 即可，去掉部分的倒数和上极限是 $`O(\epsilon)`$。

## 3. 达到上界

固定 $`0< c<\min(A,1)`$。取 $`z\to\infty`$，令

```math
 F_z=\{p:\sqrt{\log z}< p\le c\log z\},\qquad
 D_0=\prod_{p\in F_z}p,\qquad n=\prod_{p\le z,\ p\notin F_z}p .
```

由素数定理，$`H\sim z`$ 且 $`\log D_0\sim c\log z`$，故模数合法。此时 (2) 中的计数上界达到等号至 $`o(1)`$。确实，允许的素数恰是 $`z`$ 以下不在 $`F_z`$ 中的素数，用 $`z`$ 代替 $`\sqrt Q`$ 只改动 $`o(1)`$，而 $`\kappa_1`$ 中的欧拉乘积趋于 1，因为缺失素数的下端趋于无穷。于是

```math
 \kappa_1\longrightarrow(1-\log2)/2,\qquad
 \sum_{p\in F_z}\frac{\log p}{pZ}\longrightarrow1/2.
```

这证明 (1)。它排除的是在条件比较中以固定误差丢弃所有禁止项的做法。对原积分仍可在全局扣除实际主弧。下一步转回整数矩阵，在两端先筛去小素因子，检查剩余素因子能否用同一小维数的置换读出。

[HeightPeak.lean](../lean/HeightPeak.lean) 严格核验六条有限声明，包括截点不等式、指数界、极值和取整。渐近式、极值构造与必要性为纸面证明，原题未证。
