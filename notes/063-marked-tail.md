# 063 · 用右侧尾量控制截点附近的除数权

2026-12-14 · [题面](../README.md) · [前一篇](062-sparse-conductor.md) · [Lean](../lean/MarkedTail.lean)

把一个平方自由除数写成 $`rp`$，标出素数 $`p`$ 并给它权重 $`\log p`$。如果有许多更大的可选素数，就固定 $`r`$，把当前项与截点右边的项比较。若这样的素数很少，就固定 $`p`$ 反过来对 $`r`$ 求和。这样可以用右尾直接控制局部质量，不必预先规定素数集的形状。

## 1. 一个对所有有限素数集都成立的估计

任取有限素数集 $`A`$。令 $`w_A(d)=\mu(d)^2/\varphi(d)`$，但只要 $`d`$ 有一个素因子不在 $`A`$ 中就将权置零。定义

```math
 U_A(X)=\sum_{d\le X} w_A(d),\quad
 W_A=\sum_d w_A(d),\quad N_A(X)=W_A-U_A(X).
```

$`N_A(X)`$ 是严格超过 $`X`$ 的总权，没有除以 $`W_A`$。写 $`L=\log X`$。当 $`X`$ 足够大，$`K\ge c_0\log L`$，其中 $`c_0`$ 为适当的绝对常数时，有

```math
 U_A(X)-U_A(X/e)\ll \frac K L+\frac{N_A(X)}K .
 \qquad (1)
```

特别地，依次取 $`K=\sqrt L`$ 或 $`K=c_0\log L+\sqrt{L N_A(X)}`$，可得

```math
 \begin{aligned}
 U_A(X)-U_A(X/e)&\ll\frac{1+N_A(X)}{\sqrt L},\\[3pt]
 U_A(X)-U_A(X/e)&\ll\frac{\log L}L+\sqrt{\frac{N_A(X)}L}.
 \end{aligned}
 \qquad (2)
```

下面的推导均为纸面证明。主要用途是比较不同截点下的尾量与一个固定正常数之和。

## 2. 两次交换求和

令 $`b(p)=(\log p)/(p-1)`$。由 [008 第 3 节](008-divisors.md) 的全体除数权估计及 [Mertens 带对数估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，对任何 $`Y>0`$ 有

```math
 U_A(Y)-U_A(Y/e)\ll1,\qquad
 \sum_{Y/e< p\le Y} b(p)\ll1.
 \qquad (3)
```

将 $`\log d`$ 展开为不同素因子的对数和，利用 $`w_A(rp)=w_A(r)/(p-1)`$，得到

```math
 \begin{aligned}
 &(L-1)\big(U_A(X)-U_A(X/e)\big)\\[3pt]
 &\quad\le\sum_{X/e< d\le X}w_A(d)\log d\\[3pt]
 &\quad=\sum_{r\le X}w_A(r)
 \sum_{\substack{p\in A,\ p\nmid r\\X/(er)< p\le X/r}} b(p).
 \end{aligned}
 \qquad (4)
```

对每个 $`r`$ 定义 $`B(r)=\sum_{p\in A,\ X/r< p\le X} b(p)`$。定义中先不排除整除 $`r`$ 的素数。

**当 $`B(r)>2K`$ 时。** 排除整除 $`r`$ 的素数，至多损失 $`O(\log L)`$。确实，$`p\le L`$ 用 Mertens 估计，较大的用 $`\sum_{p\mid r}\log p\le L`$。所以仍有至少 $`K`$ 的质量。由 (3)，该行内和至多为下式的常数倍

```math
 \frac1K\sum_{\substack{p\in A,\ p\nmid r\\X/r< p\le X}} b(p).
```

乘回 $`w_A(r)`$ 并求和。每对 $`(r,p)`$ 满足 $`X< rp\le X^2`$，对同一个乘积 $`d`$ 所有标记的对数之和至多为 $`\log d`$。因此这部分至多

```math
 \ll\frac1K\sum_{X< d\le X^2}w_A(d)\log d
 \le \frac{2L}K N_A(X).
 \qquad (5)
```

**当 $`B(r)\le2K`$ 时。** 若 $`p`$ 出现在 (4) 内和中，则 $`p\le X/r< ep`$。由 (3)，

```math
 \sum_{\substack{q\in A\\p< q\le X}} b(q)\le2K+O(1).
```

取在这部分出现的最小 $`p`$ 即知，所有出现过的不同素数合计 $`b`$ 权至多为 $`2K+O(1)`$。若没有这样的素数，贡献为零。现在固定一个 $`p`$，相应的 $`r`$ 满足 $`X/(ep)< r\le X/p`$，总 $`w_A`$ 权由 (3) 控制在常数内。所以整部分为 $`O(K)`$。

合并两部分再除以 $`L-1`$，即得 (1)。这里互素性有两处作用，既保证对数标记准确计权，也保证 (5) 中每个新乘积仍是平方自由除数。

## 3. 对数变化和主弧系数

固定 $`c>0`$ 和 $`0\le B\le1`$。对任意 $`Y\ge X`$，由 (2) 第一式，

```math
 0\le\log\frac{c+B N_A(X)}{c+B N_A(Y)}
 \ll_c\frac{1+\log(Y/X)}{\sqrt{\log X}} .
 \qquad (6)
```

先处理 $`Y/e\le X\le Y`$，用 $`\log(1+v)\le v`$ 以及 $`B(1+N_A(Y))\ll_c c+B N_A(Y)`$。再从 $`Y`$ 开始每步除以 $`e`$，最后一步可以更短，累加即可。

一个应用是对冻结主弧使用**不带平移**的截点。设 $`n`$ 是充分大的偶数，$`H=\log n`$、$`h=\log H`$、$`A`$ 是 $`n`$ 的素因子集，$`B_A=\prod_{p\notin A}(1-1/(p-1)^2)`$。此时

```math
 \mathfrak S(n)-\frac{M(n)}n
 = B_A N_A(H^2)+O\left(\frac{1+B_A N_A(H^2)}{\sqrt h}\right).
 \qquad (7)
```

证明可从 [004 第 2 节](004-truncation.md) 直接开始。令 $`Q=\lfloor\log_2(n+2)\rfloor^2`$，$`L=\log Q`$。由该节的误差分解和 [001](001-multiples-of-six.md) 的主弧精度，左边与 $`B_A N_A(Q)`$ 之差为

```math
 \ll H^{-8}+\sum_{d\le Q}w_A(d)\sqrt{d/Q}.
```

对 $`d\le\sqrt Q`$ 用 $`U_A(\sqrt Q)\ll L`$，代价 $`O(Le^{-L/4})`$。其余按 $`Qe^{-j-1}< d\le Qe^{-j}`$ 划分，$`0\le j\le L/2`$。由 (2) 第一式和 (6) 取 $`c=B=1`$，每段的贡献至多

```math
 \ll e^{-j/2}\frac{1+N_A(Q)}{\sqrt L}
 \exp\left(O\left(\frac{1+j}{\sqrt L}\right)\right).
```

合计 $`O((1+N_A(Q))/\sqrt L)`$。由 $`\log Q=2h+O(1)`$，再用 (6) 将截点换成 $`H^2`$。因 $`2\in A`$，$`B_A`$ 有绝对正常数下界，得到 (7)。

当尾量很大时，[046](046-cutoff-shift.md) 的平移公式仍有更好的绝对误差。(7) 适合放入有固定正常数的分母中取对数，下一步会利用这个区别。

## 4. 核验范围

[MarkedTail.lean](../lean/MarkedTail.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/MarkedTail.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.MarkedTail.mark | 在任意有限集合的全部子集上标记一项，移除该项后证明对应关系为双射且保持权重 |
| BOC.MarkedTail.rows | 固定余因子时用更大素数的质量控制一行 |
| BOC.MarkedTail.top | 反过来固定素数时用单位区间内的质量控制总和 |
| BOC.MarkedTail.budget | 合并这两种估计并归一化 |
| BOC.MarkedTail.logStep | 从相对误差得到一步对数变化上界 |

具体素数权的估计与 (1)–(7) 为纸面证明。未对原题作新的未证假设，冻结命题仍未证。
