# 046 · 将带符号的主弧截断化为一次平移

2026-12-14 · [题面](../README.md) · [前一篇](045-bias-criterion.md) · [Lean](../lean/CutoffShift.lean)

主弧中有两处会改变截尾。积分只取一段，分母中不整除和数的素数还会带入负号。这里把两者合并到**一个新的分母上限**中，得到一致的绝对误差。这个结论不使用实零点或 [045](045-bias-criterion.md) 的两个未证前提。

## 1. 平移公式

写 $`H=\log n`$、$`h=\log H`$，$`n`$ 为充分大的偶数，$`Q=\lfloor\log_2(n+2)\rfloor^2`$。允许 $`A`$ 为任意有限素数集，要求 $`2\in A`$、$`\sum_{p\in A}\log p\le2H`$。令

```math
 w_A(d)=\frac{\mu(d)^2}{\varphi(d)}
 \mathbf 1_{\{p\mid d\ \Rightarrow\ p\in A\}},\qquad
 U_A(x)=\sum_{d\le x} w_A(d),
 \qquad W_A=\prod_{p\in A}(1-1/p)^{-1}.
```

指示函数对全部素数 $`p`$ 作要求。设 $`B_A=\prod_{p\notin A}(1-1/(p-1)^2)`$，$`S_A=W_A B_A`$。定义

```math
 \kappa_0=\int_{\mathbb R}
 \left(\frac{\sin(\pi z)}{\pi z}\right)^2
 \log\max(1,|z|)\,dz,\qquad
 \kappa_A=\kappa_0-\sum_{p\notin A}\frac{\log p}{p(p-2)}.
 \qquad (1)
```

这些常数一致有界。令 $`A`$ 为 $`n`$ 的全部不同素因子时，有

```math
 \frac{M(n)}n=B_A U_A(Qe^{-\kappa_A})+O(h^{-1/2}).
 \qquad (2)
```

因此 $`M(n)/n\le\mathfrak S(n)+O(h^{-1/2})`$，改进了 045 中的单侧误差。按 [008](008-divisors.md) 的独立选取模型，$`V_A`$ 是各素数以概率 $`1/p`$ 选入的乘积。等价地，

```math
 \mathfrak S(n)-M(n)/n
 =S_A\Pr(V_A>Qe^{-\kappa_A})+O(h^{-1/2}).
 \qquad (3)
```

这里使用了 $`S_A=\mathfrak S(n)`$。直接在右边保留 $`Q`$ 而不作平移，已有的边界估计只给 $`O(1)`$ 级的绝对误差。

## 2. 一致的局部直线近似

令 $`D_A=U_A(Q)-U_A(Q/e)`$。对第 1 节允许的每个集合和所有实数 $`v`$ 都有

```math
 0\le D_A\ll1,\qquad
 U_A(Qe^v)=U_A(Q)+vD_A+
 O\left(\frac{(1+|v|)^2}{\sqrt h}\right).
 \qquad (4)
```

先记 $`W_A\ll h`$。对不超过 $`H`$ 的素数用 [Mertens 公式](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，其余素数的倒数和至多 $`2/h`$。由于 $`w_A`$ 不超过 [008 第 3 节](008-divisors.md) 的全体权 $`w`$，任何单位长度的对数区间内总质量 $`O(1)`$，故斜率有界。$`|v|>h/4`$ 时用 $`U_A\le W_A`$ 已经足够。

**第一种估计。** 设 $`|v|\le h/4`$。对 $`|\log(x/Q)|\le h/3`$，有

```math
 U_A(x)-U_A(x/e)\ll W_A/h .
 \qquad (5)
```

在 $`x/e< d\le x`$ 内有 $`\log d\gg h`$。将 $`\log d=\sum_{p\mid d}\log p`$ 用于平方自由数，写 $`d=pa`$，得到

```math
 \sum_{x/e< d\le x} w_A(d)\log d
 \le\sum_a w_A(a)
 \sum_{x/(ea)< p\le x/a}\frac{\log p}{p-1}
 \ll W_A .
```

内和用 Mertens 带对数估计。分成单位区间后，(4) 的绝对误差至多 $`O((1+|v|)W_A/h)`$。当 $`W_A\le\sqrt h`$ 已足够。

## 3. 总权重大时作反向卷积

写 $`w_A=(d\mapsto 1/d)*g_A`$，星号表示狄利克雷卷积。直接相乘可得乘法函数 $`g_A`$ 的局部系数

```math
 g_A(p)=
 \begin{cases}1/(p(p-1))&p\in A,\\[2pt]-1/p&p\notin A,\end{cases}
 \qquad
 g_A(p^2)=-\frac{\mathbf1_{p\in A}}{p(p-1)} ,
```

三次及以上为零。由欧拉乘积，

```math
 \sum_{b\le Qe^{h/2}} |g_A(b)|
 \ll\prod_{p\le Qe^{h/2},\ p\notin A}(1+1/p)
 \ll \frac h{W_A}.
 \qquad (6)
```

第一步中 $`p\in A`$ 的绝对局部因子形成收敛乘积。第二步用 $`1+1/p\le(1-1/p)^{-1}`$，再除去 $`A`$ 的局部因子。上限以外属于 $`A`$ 的素数由对数总量界可知只产生有界因子。

若 $`[X,Y]\subset[Qe^{-h/2},Qe^{h/2}]`$，则

```math
 \sum_{X\le b\le Y}|g_A(b)|
 \ll \frac{1+\log(Y/X)}{W_A}.
 \qquad (7)
```

确实，将左边各项乘以 $`\log b\gg h`$，按恰整除的素数幂写 $`b=ap^j`$。固定 $`a`$ 时，内和

```math
 \sum_{j=1,2}\ \sum_{X/a\le p^j\le Y/a}
 |g_A(p^j)|\log(p^j)\ll1+\log(Y/X)
```

由 Mertens 估计和 $`\sum_p(\log p)/p^2<\infty`$ 得到。对 $`a`$ 用 (6)，即得 (7)。

对 $`|\log(x/Q)|\le h/4`$，将调和和代入卷积，

```math
 U_A(x)=\sum_{b\le x}g_A(b)(\log(x/b)+\gamma)+O(1/W_A).
 \qquad (8)
```

误差至多为常数乘 $`\sum_{b\le x}|g_A(b)|b/x`$。$`b< Qe^{-h/2}`$ 的部分用 (6) 及 $`b/x\le e^{-h/4}`$。其余按 $`\log(x/b)`$ 的单位区间用 (7) 后求几何级数。

取 $`x=Qe^v`$ 与 $`Q`$ 比较，公共区间上每项的对数差就是 $`v`$。改变求和上限并将斜率统一成 $`\sum_{b\le Q}g_A(b)`$，由 (7) 只需支付 $`O((1+|v|)^2/W_A)`$。取 $`v=-1`$ 得知此斜率与 $`D_A`$ 仅差 $`O(1/W_A)`$。因此 $`W_A>\sqrt h`$ 时也得到了 (4)。两种估计分别利用了 $`W_A`$ 和它的倒数。

## 4. 有符号平均为什么只移动一次

记 $`d\nu(z)=(\sin(\pi z)/(\pi z))^2 dz`$，这是一份概率测度，见 [001](001-multiples-of-six.md)。令 $`b`$ 只取素因子均在 $`A`$ 外的正整数，$`c_b=\mu(b)/\varphi(b)^2`$。原题中 $`A`$ 为和数的素因子集时，由 001 第 2 节及 [004 的分母分解](004-truncation.md)，

```math
 \frac{M(n)}n=
 \sum_b c_b\int_{\mathbb R}
 U_A\left(\frac{Q}{b\max(1,|z|)}\right)d\nu(z)
 +O(H^{-1}).
 \qquad (9)
```

分母为 $`db`$。它须同时满足 $`db\le Q`$ 和 $`|z|db\le Q`$，这解释了最大值。式 (9) 右边的和对任意允许的 $`A`$ 都有意义。

在 (4) 中取 $`v=-\log b-\log\max(1,|z|)`$，再按 (9) 加权。因为 $`\sum_b|c_b|(1+\log b)^2`$ 和 $`\nu`$ 下的二阶对数矩均一致有界，误差为 $`O(h^{-1/2})`$。常数项的权重为 $`B_A`$。一次项用

```math
 \frac1{B_A}\sum_b c_b\log b
 =-\sum_{p\notin A}\frac{\log p}{p(p-2)}
```

计算，这是将各素数贡献分开并除以对应局部因子的结果。故 $`v`$ 的带符号平均除以总质量后恰为 $`-\kappa_A`$。再对这个固定位置用一次 (4)，就得到 (2)。该步保留负号到最后，不能把 $`c_b`$ 换成其绝对值。

## 5. 核验范围

[CutoffShift.lean](../lean/CutoffShift.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/CutoffShift.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.CutoffShift.signedShift | 任意实权下，由局部直线近似及质量、一阶矩、绝对二阶矩得到单次平移的误差 |
| BOC.CutoffShift.localMean | 一个缺失素数对带符号对数平均的贡献 |

卷积与局部估计、主弧分解、矩的存在和 (2) 仍为纸面证明。下一步在相同导子限制下比较可自由加入的素数。加入一个素数既改变除数分布也改变 (1)，两处变化必须一起计算。冻结命题未证。
