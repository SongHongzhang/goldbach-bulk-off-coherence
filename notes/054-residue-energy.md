# 054 · 在每个目标余类中估计素数对的次弧误差

2026-12-14 · [题面](../README.md) · [前一篇](053-window-gap.md) · [Lean](../lean/ResidueEnergy.lean)

[041](041-progression-mean.md) 在一条等差数列上取了一次平均。想知道数列内有多少项偏离主项，需要二阶估计。这里先处理一个辅助圆上的次弧。关键是先对**所有输入余类**求平方和，再固定**一个输出余类**用 Bessel 不等式。估计对每个输出余类分别成立。

## 1. 余类上的傅里叶和

设 $`n`$ 充分大，$`H=\log n`$、$`R=H^{200}`$，取任意整数 $`1\le D\le n^{1/10}`$。写 $`e(x)=\exp(2\pi i x)`$，令

```math
 S_a(\theta)=
 \sum_{\substack{p\le3n,\ p\ {\rm prime}\\p\equiv a\bmod D}}
 (\log p)e(p\theta/D),\qquad
 \mathcal E(\theta)=\sum_{a\bmod D,\ (a,D)=1}|S_a(\theta)|^2.
```

在 $`\mathbb R/\mathbb Z`$ 上，去掉所有分母 $`q\le R`$ 的既约分数周围半径 $`2DR/n`$ 的弧，余下记作 $`\mathfrak m`$。这里的圆参数是原频率乘以 $`D`$，弧与冻结题面的弧不同。纸面结论是

```math
 \sup_{\theta\in\mathfrak m}\mathcal E(\theta)
 \ll\frac{n^2}{D H^{180}}.
 \qquad (1)
```

给定任意余类 $`t\bmod D`$，定义

```math
 G_t(\theta)=
 \sum_{\substack{a\bmod D\\ (a,D)=(t-a,D)=1}}
 S_a(\theta)S_{t-a}(\theta).
```

虽然 $`S_a`$ 本身可以不具周期 1，但 $`G_t(\theta)e(-t\theta/D)`$ 具有周期 1。对整数 $`m\equiv t\bmod D`$，令

```math
 B_t(m)=\int_{\mathfrak m} G_t(\theta)e(-m\theta/D)\,d\theta.
```

由 (1) 可得

```math
 \sum_{m\in\mathbb Z,\ m\equiv t\bmod D}|B_t(m)|^2
 \ll\frac{n^3}{D H^{179}}.
 \qquad (2)
```

因此在**每条**这样的数列中，$`|B_t(m)|>n/H^{10}`$ 的整数至多 $`O(n/(D H^{159}))`$ 个。没有对 $`t`$ 再取平均，也不要求 $`D`$ 没有小素因子。

## 2. 两个几何和估计

对 $`\theta\in\mathfrak m`$，用 Dirichlet 逼近取既约 $`b/q`$ 满足

```math
 R< q\le\frac n{DR},\qquad
 |\theta-b/q|\le 1/q^2 .
```

确实，以 $`\lfloor n/(DR)\rfloor`$ 为分母上限，得到的距离至多 $`2DR/(qn)`$，所以 $`q\le R`$ 已被排除。令 $`\|x\|`$ 表示到最近整数的距离，距离为零时倒数视作无穷大。对 $`1\le J,X,Y\le 4n`$ 有

```math
 \begin{aligned}
 \sum_{j\le J}\min(Y,\|j\theta\|^{-1})
 &\ll (JY/q+Y+J+q)H,\\[3pt]
 \sum_{j\le J}\min(X/j,\|j\theta\|^{-1})
 &\ll (X/q+J+q)H .
 \end{aligned}
 \qquad (3)
```

在长度 $`\lfloor q/2\rfloor`$ 的连续整数块中，任意两点的圆距离至少 $`1/(2q)`$。因此每块除最靠近 0 的一个点外，按调和级数求和至多 $`O(q\log q)`$。第一式对余下点逐块用 $`Y`$。第二式在第一块中连最靠近 0 的点也距 0 至少 $`1/(2q)`$，后续第 $`j`$ 块的特殊项至多 $`O(X/(jq))`$，求和即得。

## 3. 分解及第一类和

先用 von Mangoldt 函数 $`\Lambda`$ 代替素数对数权。素数高次幂在全部余类中的绝对质量为 $`O(\sqrt n H^2)`$，其平方在 (1) 预算内。设 $`U=V=n^{1/4}`$，星号表示狄利克雷卷积。使用 [Vaughan 恒等式，第 17 章式 (17.6)](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=69) 的如下写法

```math
 \Lambda=\Lambda_{\le V}+\mu_{\le U}*\log
 -\mu_{\le U}*\mathbf1*\Lambda_{\le V}
 +\mu_{>U}*(\mathbf1*\Lambda_{>V}).
 \qquad (4)
```

这里 $`\mathbf1`$ 是常数函数 1。展开右边，用 $`\mathbf1*\Lambda=\log`$ 和 $`\mu*\mathbf1`$ 是卷积单位即可验证。第一项绝对质量 $`O(VH)`$。

中间两项可写为 $`kl\le3n`$ 的和，$`k\le UV`$。对 $`k`$ 的系数至多 $`O(H)`$，因为 $`\sum_{d\mid k}\Lambda(d)=\log k`$。对 $`l`$ 的权为 1 或 $`\log l`$。当 $`a`$ 为单位类时，$`k`$ 也须为单位，$`l`$ 恰在一条步长 $`D`$ 的数列中。相邻项相位相差 $`k\theta`$。用几何和、分部求和及 (3) 第二式，每个 $`a`$ 的绝对值至多

```math
 \ll H^2\sum_{k\le UV}
 \min\left(\frac{4n}{Dk},\|k\theta\|^{-1}\right)
 \ll H^3\left(\frac n{Dq}+UV+q\right)
 \ll\frac n{D H^{197}} .
```

计数中的额外 1 已由 $`Dk\le n^{3/5}`$ 吸收。平方后求和足够。

## 4. 第二类和先合并余类

最后一项写成 $`\alpha_k=\mu(k)\mathbf1_{k>U}`$ 和 $`\beta_l=\sum_{d\mid l,\ d>V}\Lambda(d)`$。所以 $`|\alpha_k|\le1`$、$`0\le\beta_l\le\log l`$。把 $`k`$ 分到 $`K< k\le2K`$，其中 $`U\le K<3n/V`$，置 $`L=3n/K`$。记该块在余类 $`a`$ 的和为 $`T_a`$。

先对 $`k`$ 用 Cauchy–Schwarz，去掉系数 $`\alpha_k`$。固定单位 $`k`$ 时，$`k^{-1}a`$ 遍历全部单位类。于是

```math
 \begin{aligned}
 \sum_{a\ {\rm unit}}|T_a|^2
 &\ll K\sum_{\substack{K< k\le2K\\(k,D)=1}}
 \sum_{r\ {\rm unit}}
 \left|\sum_{\substack{V< l\le L,\ kl\le3n\\l\equiv r\bmod D}}
 \beta_l e(kl\theta/D)\right|^2 .
 \end{aligned}
 \qquad (5)
```

此时内层已经没有 $`k^{-1}`$。右边的和非负，可以扩展到块中的全部 $`k`$。打开平方后，只留下 $`l-l'=Dv`$。相位变为 $`e(kv\theta)`$。固定 $`l,l'`$，两个截断条件恰将 $`k`$ 限制在

```math
 K< k\le \min(2K,3n/l,3n/l').
```

故 $`v=0`$ 时用 $`O(K)`$，否则用 $`O(\min(K,\|v\theta\|^{-1}))`$。每个 $`v`$ 至多有 $`L`$ 对，且 $`|v|\le L/D`$。由 (3) 第一式，

```math
 \begin{aligned}
 \sum_{a\ {\rm unit}}|T_a|^2
 &\ll KLH^2\left(K+
 \sum_{1\le v\le L/D}\min(K,\|v\theta\|^{-1})\right)\\[3pt]
 &\ll\frac{(KL)^2H^3}{D}
 \left(\frac DL+\frac1q+\frac1K+\frac{qD}{KL}\right).
 \end{aligned}
 \qquad (6)
```

因为 $`KL=3n`$、$`K,L\ge n^{1/4}`$、$`D\le n^{1/10}`$，括号为 $`O(H^{-200})`$。块数 $`O(H)`$，即使合并时付出块数的平方，仍得到 (1)。若在 (5) 合并余类之前先对各类的第二类和取绝对值相加，就难以保留分母中的 $`D`$。

## 5. 固定一个输出余类

由 Cauchy–Schwarz，$`|G_t(\theta)|\le\mathcal E(\theta)`$。同一输入余类中的两个素数相差 $`D`$ 的倍数，所以正交性和素数定理给出

```math
 \int_0^1\mathcal E(\theta)\,d\theta
 \le\sum_{p\le3n}(\log p)^2\ll nH .
```

将 Bessel 不等式用于 $`\mathbf1_{\mathfrak m}G_t(\theta)e(-t\theta/D)`$ 的整数频率，得到 (2)，因为右边至多为 $`\sup_{\mathfrak m}\mathcal E`$ 乘上这个积分。

全圆的同一系数计算两端素数都与 $`D`$ 互素的对数权素数对。对 $`0< m\le3n`$，漏掉的每一对至少有一个素数整除 $`D`$，合计 $`O(H^3)`$。下一步在去掉的弧上计算主项，检查是否能把 041 的一次平均加强为同一余类内绝大多数和数的估计。

## 6. 核验范围

[ResidueEnergy.lean](../lean/ResidueEnergy.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ResidueEnergy.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ResidueEnergy.cs | 复数有限和的平方估计 |
| BOC.ResidueEnergy.rotate | 固定一个乘数后用群置换合并全部输入余类 |
| BOC.ResidueEnergy.pairs | 余类平方和恰等于同余配对之和 |
| BOC.ResidueEnergy.phase | 余因子差为模数倍数时的相位约分 |
| BOC.ResidueEnergy.scale | (6) 的尺度恒等式 |

分解后的解析估计、几何和、积分及例外数目为纸面证明。这里没有得到每个和数的逐点结论。冻结命题未证。
