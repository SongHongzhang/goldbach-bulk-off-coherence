# 021 · 倍数上的平均值与奇偶两项能量

2026-12-14 · [题面](../README.md) · [前一篇](020-odd-bias.md) · [Lean](../lean/ShiftProjection.lean)

当和数能被 $`D`$ 整除时，配对的两端落在模 $`D`$ 的相反类里。[020](020-odd-bias.md) 只用到这种配对的一个必要条件。这里把冻结积分在这些倍数上的指数平均分成三项。**中心截尾和偶部只能增加主项。唯一带负号的是奇部的平移差平方和。**

## 1. 保留截尾的公式

令 $`X`$ 趋于无穷，$`H=\log X`$，$`h=1+\log H`$。取偶数 $`2\le D\le X`$，$`U=(\mathbb Z/D\mathbb Z)^\times`$，$`Z=D/\varphi(D)`$。在整个加法群上用求和内积，定义

```math
u(a)=\frac{\mathbf1_U(a)}{\varphi(D)},\qquad
r(a)=\frac{\mathbf1_U(a)}X\sum_{p\equiv a\bmod D}(\log p)e^{-p/X},
\qquad r^\vee(a)=r(-a).
```

将相对均匀分布的偏差拆成 $`b=(r+r^\vee)/2-u`$ 与 $`c=(r-r^\vee)/2`$。取 $`L=L_{\lfloor X\rfloor}`$，$`Q=Q_{\lfloor X\rfloor}`$，定义

```math
Af(a)=\frac1{2L}\sum_{j=1}^L(f(a+2^j)+f(a-2^j)),\qquad
\mathcal E(f)=D\langle f,(1-A)f\rangle
=\frac D{2L}\sum_{j=1}^L\sum_a(f(a+2^j)-f(a))^2.
```

沿用 [001](001-multiples-of-six.md) 的 $`T`$，包括分母端点在内，写

```math
V_Q(D)= Z-\sum_{\substack{q\mid D\\q\le Q}}
 \frac{\mu^2(q)}{\varphi(q)}T(Q/q)\ \ge 0 .
```

非负性来自 $`T\le1`$ 和完整除数和等于 $`Z`$。记 $`J(n)`$ 为原命题中**包括小截断**的实部。纸面结论为

```math
\boxed{\frac D{X^2}\sum_{k\ge1}e^{-kD/X}J(kD)
= V_Q(D)+\mathcal E(b)-\mathcal E(c)
+O(hD/X)+o(1).}
\qquad (1)
```

最后的 $`o(1)`$ 对上述所有 $`D`$ 一致。因此只要 $`hD/X\to0`$ 就有绝对误差趋零的等式。它覆盖 $`D\le X^{1-\varepsilon}`$，也允许 $`X/D`$ 只有 $`(1+\log\log X)^2`$。在 $`D`$ 与 $`X`$ 同阶时，(1) 的余项还不够小。

例如，取单位群的全部奇狄利克雷特征。由正交性和 $`\mathcal E(c)\le2D\sum_a c(a)^2`$，

```math
\mathcal E(c)\le
2Z\sum_{\chi(-1)=-1}\left|
 \frac1X\sum_p\chi(p)(\log p)e^{-p/X}\right|^2 .
\qquad (2)
```

故若 $`hD/X\to0`$ 且 (1) 左边沿某列小于 $`-1/1152`$，则 (2) 右边至少为 $`V_Q(D)+1/1152-o(1)`$。这对单独一个失败和数不作断言。

## 2. 平均全圆系数

由 [001](001-multiples-of-six.md) 和 [007](007-clip.md)，去掉小截断的代价为 $`o(n)`$。用无端点限制的 $`R(m)=\sum_{p+p'=m}\log p\log p'`$，约定 $`m\le0`$ 时为零。在 $`|m-n|\le\sqrt n`$ 内去掉两端的限制只改变 $`O(\sqrt n\log^2 n)`$，因为至少有一端在长度 $`O(\sqrt n)`$ 的边界内。

限制到 $`X/H^3\le n\le XH^3`$。这里 $`|L_n-L|=O(h)`$。由 [003 第 2 节](003-energy.md) 的上筛，$`R(m)\ll m(1+\log\log m)`$ 对充分大的偶数成立。因此用 $`L`$ 替换 $`L_n`$，误差除以 $`n`$ 为 $`O(h^2/H)`$。把每个 $`e^{-n/X}`$ 改成 $`e^{-m/X}`$ 的相对误差为 $`O(X^{-1/2})`$，此处 $`m=n`$ 或 $`n\pm2^j`$，$`j\le L`$。

以上限制前后删掉的两端总误差均为 $`o(1)`$。具体地，写 $`\delta=D/X\le1`$，有 $`\delta\sum_{k\ge1}k\delta e^{-k\delta}\le1`$，故逐点的 $`o(n)`$ 可以平均。小端即使用 $`O((n+\sqrt X)H^2)`$ 作界也只付出 $`O(H^2(H^{-6}+X^{-1/2}H^{-3}))`$，大端由指数衰减控制。平移后放回所有和数时，遗漏的 $`n\le0`$ 只涉及 $`0<m\le\sqrt X`$，其贡献 $`\ll D(1+\sqrt X/D)\sqrt X H^2/X^2=o(1)`$。

按素数余类整理，有一端整除 $`D`$ 的项可以略去。该端总归一化质量 $`\le\log D/X`$，另一端任一类的质量由整数求和至多为 $`O(H(1/D+1/X))`$。所以全圆部分的指数平均为

```math
D\langle r,(1-A)r^\vee\rangle+o(1)
=\mathcal E(u)+\mathcal E(b)-\mathcal E(c)
 +2D\langle b,(1-A)u\rangle+o(1).
\qquad (3)
```

这里 $`A`$ 自伴。两项奇偶混合积正好消去。

## 3. 如何消掉剩下的交叉项

记 $`B=\prod_{p\mid D,\ p>2}(p-2)/(p-1)`$。对每个移位 $`s=\pm2^j`$，单位类 $`a`$ 满足 $`a+s\in U`$ 的比例均为 $`B`$。所以

```math
D\langle u,Au\rangle=ZB
=2\prod_{p\mid D,\ p>2}(1-(p-1)^{-2})\le2.
```

先给一个对**每个移位**都成立的直接证明。对任意固定 $`N>0`$，一致有

```math
\sum_a r(a)\mathbf1_U(a+s)=B+O_N(H^{-N}).
\qquad (4)
```

去掉 $`p\mid D`$ 和 $`p=2`$ 的例外只需 $`O(H/X)`$。对奇素数，按 $`D`$ 的奇平方自由因子展开互素条件，每个 $`d`$ 给出 $`\mu(d)`$ 乘以模 $`d`$ 的既约类 $`-s`$ 上的素数质量。展开后补回例外至多多付 $`X^{-1+o(1)}`$，因为约数个数为 $`X^{o(1)}`$。

对 $`d\le X^{1/4}`$ 用 [Bombieri–Vinogradov 定理，见 Johnston 定理 1.1](https://arxiv.org/pdf/2510.10853#page=1)。具体做法是在 $`X^{3/4}\le t\le XH^2`$ 对每个固定的 $`t`$ 将 $`\pi(t;d,-s)`$ 换为 $`\pi(t)/\varphi(d)`$，逐模绝对误差之和为 $`O_A(tH^{-A})`$。乘上 $`\log t\,e^{-t/X}`$ 分部求和再除以 $`X`$，取 $`A>N+5`$ 即可。下端连同全部这些模数用整数界 $`\sum_{d\le X^{1/4}}(X^{3/4}/d+1)`$，上端用指数衰减。对 $`d>X^{1/4}`$ 且 $`d\mid D`$，实际项和预计主项逐项均为 $`O(H^2 X^{-1/4})`$，再乘 $`X^{o(1)}`$。由素数定理带任意对数幂余项，总质量为 $`1+O_N(H^{-N})`$。主项展开正是 $`B`$。

于是 $`D\langle b,Au\rangle=o(1)`$，因为 $`Z\ll h`$，两种符号都适用。素数定理也给 $`D\langle b,u\rangle=o(1)`$。这一步没有对模 $`D`$ 的每个既约类假设素数定理。

## 4. 另一条证明与可复用的条件方差

下面只用固定模素数定理与 [Brun–Titchmarsh 上界](https://arxiv.org/pdf/1410.8109#page=3) 处理 $`D\le X^{1-\varepsilon}`$ 时的交叉项，$`\varepsilon>0`$ 固定。这个证明也适用于某些没有 (4) 的权。

在 $`U`$ 上取均匀概率。令 $`F=(A\mathbf1_U)/B`$，只保留 $`p\mid D,\ 2<p\le Y`$ 的互素检验和对应的归一化因子，得到 $`F_Y`$。给定这些小素数上的剩余类，$`F`$ 的条件均值恰为 $`F_Y`$，因为对每个移位，其余局部因子按中国剩余定理独立且均值为 1。故

```math
\mathbb E_U|F-F_Y|^2=\mathbb E_U F^2-\mathbb E_U F_Y^2.
```

对两个独立均匀选取的移位 $`s,t`$（保留重数），二次矩的局部因子为

```math
a_p=\begin{cases}
1+1/(p-2),&p\mid s-t,\\[3pt]
1-1/(p-2)^2,&p\nmid s-t .
\end{cases}
```

这是从 $`p-1`$ 个单位里删掉一个或两个禁用值，再除以 $`((p-2)/(p-1))^2`$。特别地 $`p=3`$ 时第二种取值为零。令 $`b_p=1+\mathbf1_{p\mid s-t}/(p-2)`$。先放大大素数部分，再利用放大后的括号非负，得

```math
\prod_{p\le Y}a_p\left(\prod_{p>Y}a_p-1\right)
\le \prod_{p\le Y}b_p\left(\prod_{p>Y}b_p-1\right).
```

两侧都只用 $`D`$ 的奇素因子。展开右侧，只剩含有大素因子的奇平方自由除数。令 $`f(d)=\prod_{p\mid d}1/(p-2)`$，$`r_d`$ 为 2 模 $`d`$ 的阶。固定 $`s`$ 与 $`t`$ 的符号后，$`t`$ 的指数至多落在模 $`r_d`$ 的一个类中。因此

```math
\mathbb E_U|F-F_Y|^2
\le\sum_{\substack{d\mid D\\P^+(d)>Y}} f(d)
 \left(\frac1{r_d}+\frac1L\right)
\le\sum_{d>Y}\frac{f(d)}{r_d}+O(h/L).
\qquad (5)
```

这里 $`P^+`$ 是最大素因子，两个和都限奇平方自由数。由 [004 第 1 节](004-truncation.md) 首项随 $`Y`$ 趋零，且 $`\sum_{d\mid D}f(d)\ll Z`$ 来自相应局部因子之比为 $`1+O(p^{-2})`$。

最后 $`D\langle b,Au\rangle=ZB\,\mathbb E_U[(\varphi(D)b)F]`$。由 [020 第 3 节](020-odd-bias.md) 的上界，$`\varphi(D)b`$ 一致有界，常数可依赖 $`\varepsilon`$。以 $`F_Y`$ 代替 $`F`$ 的代价由 (5) 和柯西不等式控制。固定 $`Y`$ 后，只有有限多个模数，$`F_Y`$ 有界，按这些类用素数定理即可。先令 $`X`$ 再令 $`Y`$ 趋于无穷。此法只需归一化密度的二阶矩有界和每个固定小模上的均匀性。

## 5. 平均主弧时保留分母端点

对每个 $`n`$ 用 [001 第 2 节](001-multiples-of-six.md) 的主弧公式。可以把 $`Q_n,L_n`$ 换成 $`Q,L`$。事实上，绝对系数和至多为 $`\sum_{q\le Q}\mu^2(q)/\varphi(q)\ll h`$，换 $`L`$ 只付出 $`O(h^2/H)`$。在第 2 节的范围内 $`|Q_n-Q|\ll Hh`$。公共分母处用 $`|xT'(x)|\ll1`$ 给出的误差 $`O(h^2/H)`$，进出端点的分母用 $`1/\varphi(q)\ll h/q`$ 也给出同样的界。这些误差均按除以 $`n`$ 后计算。范围外原公式和固定参数公式都可按第 2 节的尾界处理。

对固定 $`s=0`$ 或 $`\pm2^j`$，主弧所需的每项平均是

```math
\delta\sum_{k\ge1}(k\delta)e^{-k\delta} c_q(kD+s),
\qquad c_q(m)=\sum_{d\mid q}d\mu(q/d)\mathbf1_{d\mid m}.
```

同余式 $`d\mid kD+s`$ 或无解，或给出一步长 $`d/(D,d)`$ 的等差数列。将指示函数换成自然密度，误差为 $`O(\delta)`$，与步长无关。这是因为初段计数与密度乘长度的差至多 1，而 $`t e^{-t}`$ 的总变差有界、积分为 1。故全部误差至多

```math
O\left(\delta\sum_{q\le Q}\frac{\mu^2(q)}{\varphi(q)^2}
 \sum_{d\mid q}d\right)=O(\delta h).
```

右边用欧拉乘积，局部增加量 $`(p+1)/(p-1)^2=1/p+O(p^{-2})`$，再用 [Mertens 乘积公式](https://dms.umontreal.ca/~andrew/Courses/Chapter2.pdf#page=16)。

按密度求出的周期均值恰为 $`\mathbf1_{q\mid D}c_q(s)`$，直接在 Ramanujan 和中对 $`k`$ 求一个完整周期即可。中心遂给出 $`Z-V_Q(D)`$。非零移位处，平方自由 $`q`$ 的奇素因子各给 $`-1`$，因子 2 给 $`1`$。于是可以补全分母和并把 $`T`$ 换为 1，误差由 $`\sum_q\mu^2(q)/\varphi(q)^2`$ 的绝对收敛一致控制。所得正好为 $`ZB`$。因此主弧差为

```math
Z-V_Q(D)-ZB+O(\delta h)+o(1)
=\mathcal E(u)-V_Q(D)+O(\delta h)+o(1).
```

从 (3) 中减去此式即得 (1)。

## 6. 核验范围与下一步

[ShiftProjection.lean](../lean/ShiftProjection.lean) 使用 Lean 4.36.0 和与 [009](009-marks.md) 相同的 Mathlib，以下引理严格通过，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ShiftProjection.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ShiftProjection.localPair | 两种局部因子的化简及非负性 |
| BOC.ShiftProjection.productTail | 两段有限乘积的差与上界的比较 |
| BOC.ShiftProjection.projection | 给定分组均值时的平方差恒等式 |
| BOC.ShiftProjection.shift | 任意有限置换及逆置换的配对差分公式 |
| BOC.ShiftProjection.split | 一条边上拆开两种符号的乘积 |

条件均值的数论解释、分布定理、主弧平均与极限均为纸面推导。还缺奇部能量相对偶部的上界，以及从平均回到单个和数的方法。下一步取 $`D=n`$，把指数权换成原来的有限区间，检查哪些误差可以直接算出，并保留相反余类的配对信息。
