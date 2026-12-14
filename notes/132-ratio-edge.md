# 132 · 中心主弧比例的下一项

2026-12-14 · [题面](../README.md) · [比例极限](008-divisors.md) · [绝对差额](130-peak-loss.md) · [Lean](../lean/RatioEdge.lean)

[008](008-divisors.md) 算出中心主弧与完整奇异级数之比的最小极限。现在计算下一项，并找出达到这一精度的整数。记

```math
 \begin{gathered}
 H=\log n,\qquad h=\log H,\qquad c=1-\log 2,\qquad \alpha=1+2c,\\[3pt]
 M=\{p\le H:p\nmid n\},\quad E=\{p>H:p\mid n\},\quad
 N=\sum_{p\in M}\frac{\log p}p,\qquad s=h\sum_{p\in E}\frac1p,\\[3pt]
 \Xi=e^\gamma h\,\frac{[K_c]}{\mathfrak S(n)}-\alpha h-c(q_0+C_T).
 \end{gathered}
```

这里 $`[K_c]=M(n)/n`$ 中的 $`M(n)`$ 是 001 的中心积分，$`\mathfrak S`$ 见 004，$`q_0,C_T`$ 见 [129](129-arc-peak.md)。对充分大的偶数有以下纸面结论。

```math
 \Xi\ge-O(1/h),\qquad
 \Xi=O(1)\iff N=O(1),\qquad
 \Xi\to0\iff N\to0.\qquad (1)
```

后两条沿任意趋于无穷的偶数序列理解。例如从 $`\prod_{p\le y}p`$ 删去一个 $`p_0\sim\sqrt{\log y}`$，则 $`N\to0`$，但 130 的 $`r=h\sum_{p\in M}1/p\to\infty`$。这里 $`H=\vartheta(y)-\log p_0`$，由 129 第 2 节的短段估计，移动端点引入的误差趋于零。这个例子达到比例下界的常数精度，却离主弧差的上界越来越远。

## 1. 有界缺失量上的展开

令 $`t_p=\log p/h`$。将 130 的位置权延拓，定义

```math
 f(t)=\alpha-
 \begin{cases}
 3-2t-(2-t)\log(2-t),&0\le t\le1,\\[3pt]
 (2-t)_+,&t>1.
 \end{cases}
```

对固定 $`K`$，当 $`N\le K`$ 时有

```math
 \Xi=h\sum_{p\in M}\frac{f(t_p)}p
      +c\sum_{p\in M}\frac{\log p}{p(p-2)}-2cs+O_K(1/h).\qquad (2)
```

第二项即使只有一个固定的小素数缺失，也不能省略。为证明它，先计算基准和，再比较各个归一化的局部因子。

令 $`V=U_{B_H}`$。对任意 $`v\ge0`$，有

```math
 V(Qe^{-v})=h(\alpha-f(v/h))+c(q_0+C_T)+O((1+v)/h).\qquad (3)
```

事实上，若 $`v\le h`$，取 $`Y'=\log Q-v`$。129 第 3 节的容斥仍给出 $`2Y'-h+C_T-(Y'+C_T)\log(Y'/h)+O(1/h)`$，因为 $`Y'\ge h`$，余项积分为 $`O(1/h)`$，双素数项为 $`O(1/h^2)`$。以 $`2h-v`$ 为展开点，常数项为 $`(1-\log(2-v/h))(q_0+C_T)`$，与 (3) 之差为 $`O(v/h)`$。若 $`v>h`$，只需 $`V(Qe^{-v})=(2h-v)_++O(1)`$，见 130 第 3 节。

## 2. 局部因子的归一化

令 $`z_p`$ 表示把自变量 $`X`$ 换成 $`X/p`$。设 $`Z=\prod_{p\le H}(1-1/p)^{-1}`$。由 [008](008-divisors.md) 所引 Mertens 乘积公式确定常数，再用 129 的素数定理对数尾分部求和，

```math
 Z=e^\gamma h(1+O(h^{-5})).
```

具体地，$`\log Z`$ 中素数一次项减 $`\log h`$ 后到其极限的误差为 $`O(\int_H^\infty dx/(x\log^6 x))`$，二次及更高次项的尾为 $`O(1/H)`$。

基准 $`V/Z`$ 的每个 $`p\le H`$ 因子是 $`1+(z_p-1)/p`$。由 [004 第 2 节](004-truncation.md)，真实中心主弧除以 $`\mathfrak S(n)`$ 后，整除 $`n`$ 的素数使用这个因子，未整除者使用 $`(1-z_p/(p-1)^2)/(1-1/(p-1)^2)`$。因此在 $`V`$ 上应当再作用

```math
 \Gamma_p(z)=
 \begin{cases}
 1+\dfrac{1-z}{(p-2)(1+z/(p-1))},&p\in M,\\[3pt]
 1+(z-1)/p,&p\in E.
 \end{cases}\qquad (4)
```

缺失素数为奇数，可以按几何级数展开。$`p>H`$ 且 $`p\nmid n`$ 的因子与恒等算子的差的绝对系数和为 $`O(1/p^2)`$，全部略去的误差为 $`O_K(h/H)`$。这里和下文 $`e^\gamma h/Z`$ 与 1 的差只损失 $`O_K(h^{-4})`$，001 的主弧积分误差在归一化后也可忽略，因为 $`\mathfrak S(n)\ge2C_2`$。

将 (4) 看成支撑在 $`v=k\log p`$ 上的有符号离散测度。各因子总质量为 1，绝对质量为 $`1+O(1/p)`$，绝对一阶矩为 $`O((\log p)/p)`$。前者的乘积和后者的和均为 $`O_K(1)`$，这里用 $`\sum_{p\in E}(\log p)/p\le1`$。故作用于 (3) 的误差为 $`O_K(1/h)`$。这也说明了略去其余因子时误差的一致性。

## 3. 为什么只有单素数项留下

有 $`f(0)=0`$，$`f`$ 是 1-Lipschitz 函数，且

```math
 |f(x+y)-f(x)-f(y)|\le2xy\quad(x,y\ge0).
```

当两者均不超过 1，利用 $`f'`$ 在 $`[0,2]`$ 上的 1-Lipschitz 性，端点用单侧导数。若有一个不小于 1，直接用函数的 Lipschitz 界。归纳得多项和的误差至多为 $`2\sum_{i< j}x_i x_j`$。取 $`x_i=v_i/h`$，在第 2 节的乘积测度下对误差取绝对值积分，再乘 $`h`$，代价是 $`O_K(1/h)`$。因此只须将 $`-h f`$ 对每个单独的局部因子积分，其余因子的总质量均为 1。

对 $`p\in M`$，单项为

```math
 \frac{h}{p-2}\sum_{k\ge0}\left(\frac{-1}{p-1}\right)^k
    \big(f((k+1)t_p)-f(kt_p)\big).
```

括号换成 $`f(t_p)`$ 的误差至多 $`2kt_p^2`$。求和后每个素数损失 $`O((\log p)^2/(hp^2))`$，合计 $`O(1/h)`$。主项为

```math
 h f(t_p)\frac{p-1}{p(p-2)}
 =\frac{h f(t_p)}p+\frac{c\log p}{p(p-2)}
  +O\left(\frac{(\log p)^2}{hp^2}\right),
```

因为 $`f(t)=ct+O(t^2)`$。对 $`p\in E`$，单项为 $`-hf(t_p)/p`$，把 $`f(t_p)`$ 换成 $`f(1)=2c`$ 只需 130 第 3 节的 $`\sum_{p\in E}\log(p/H)/p\ll1/h`$。这就证明了 (2)。

## 4. 从有界缺失量到所有偶数

先看 $`N\le K`$。记 $`d=\sum_{p\in M}(\log p)/H`$。由 131 第 1 节的新增素数比较，$`s\le\log(1+d)+O(1/h)`$。这里取 $`b=1+d\in[1,3]`$，对数预算给出 $`\sum_{p\in E}(\log p)/H\le d+O(h^{-5})`$，固定比例区间上的分部求和误差对这些 $`b`$ 一致。

在 $`[0,1]`$ 上凸性给出 $`ct\le f(t)\le2ct`$。还可逐项使用

```math
 f(t_p)\ge ct_p(1+p/H)-O(t_p/h).
```

对 $`p\le H/h`$ 由前一界即得。对其余素数，置 $`x=h(1-t_p)\in[0,\log h]`$。由 $`f(1)=2c,\ f'(1)=1`$，只需 $`ct_p(1-e^{-x})\ge(1-2c)x/h`$，这由 $`1-e^{-x}\ge x/(1+x)`$ 和 $`t_p\to1`$ 一致成立。代入 (2) 得

```math
 \Xi\ge c(N-d)+2c(d-\log(1+d))-O_K(1/h).\qquad (5)
```

因 $`N\ge d`$，两项均非负。若 $`\Xi\to0`$，则 $`d\to0`$ 且 $`N-d\to0`$。反过来 $`N\to0`$ 时，(2) 的上界为 $`O(N)+O_K(1/h)`$。

现在若 $`N\to\infty`$，我们证明 $`\Xi\to\infty`$。用 [008](008-divisors.md) 的正分布函数 $`F_A`$。由 004 的 $`E\log Q\ll1+W`$ 及 $`\mathfrak S(n)\gg W`$（此处 $`E`$ 指该文的边界误差），

```math
 e^\gamma h[K_c]/\mathfrak S(n)=e^\gamma h F_{A_n}(Q)+O(1).
```

任取固定 $`L>0`$，从 $`M`$ 中逐项选出 $`M'`$，使 $`L\le\sum_{p\in M'}(\log p)/p\le L+1`$。由 008 的单调性，$`F_{A_n}(Q)\ge F_{(B_H\setminus M')\cup E}(Q)`$。

对右端重复第 1 至 3 节，用硬截断 $`\mathbf1_{X\ge1}`$ 代替 $`T_0`$，故 $`C_T`$ 去掉积分项，记所得常数为 $`C_*`$。没有负权，缺失素数的相对因子是 $`1+(1-z)/((p-1)(1+z/(p-1)))`$。于是第 3 节的单项主系数恰为 $`1/p`$，得到

```math
 e^\gamma h F_{(B_H\setminus M')\cup E}(Q)
 =\alpha h+c(q_0+C_*)+
    h\sum_{p\in M'}\frac{f(t_p)}p-2cs+O_L(1/h).
```

这里的下界扣去 $`\alpha h`$ 后至少为 $`cL-O(1)-O_L(1/h)`$，因为 $`s\le1`$。先令 $`n`$ 趋于无穷再让 $`L`$ 增大即可。结合有界情形得到 (1)。特别地，若一致下界失败，可选 $`h\Xi\to-\infty`$ 的子列，再分出 $`N`$ 有界或趋于无穷的子列，均矛盾。

## 5. 固定缺失量时的转折

还可以给出 $`N\to L`$ 时 $`\Xi`$ 的全部极限。若同时指定 [131](131-limit-range.md) 中的重复对数比例 $`\beta\to B`$，可行条件为 $`0\le B\le1-e^{-L}`$。置 $`b=-\log(1-B)`$，则区间为

```math
 \left[
 c\min_{b\le u\le L}\big(L+u-2\log(2-B-e^{-u})\big),\quad 2cL
 \right].\qquad (6)
```

对左端函数求导，最小点是把 $`\log(3/(2-B))`$ 限制在 $`[b,L]`$ 内。当不限制 $`B`$ 时取 $`B=0`$ 就给出全区间，转折在 $`L=\log(3/2)`$。

**限制。** 取子列使 $`\sum_{p\in M,\ p\ge H/h}(\log p)/p\to u`$ 且 $`s\to S`$。该段 $`t_p`$ 一致趋于 1，故 131 的截点论证仍给出 $`b\le u\le L,\ 0\le S\le\log(2-B-e^{-u})`$。其余部分只需下界 $`f(t)\ge ct`$。由 (2) 得极限至少为 $`c(L+u-2S)`$。为证上界，先固定 $`P`$。对 $`p\le P`$，(2) 中两个正项合计为 $`c(1+1/(p-2))(\log p)/p+o(1)`$，因 $`p\ge3`$，系数至多 $`2c`$。其余素数用 $`f(t)\le2ct`$，第二项的尾和为 $`O_K(1/P)`$。令 $`P\to\infty`$ 即得上界。

**实现。** 对上述每对 $`u,S`$，沿用 131 第 2 节以 $`a=e^{-u}`$ 开始的构造，将最后删去单个小素数的动作改成删去所有

```math
 \log y< p\le e^{L-u}\log y
```

内的素数。该段对总对数的影响为 $`O_L(\log y)`$，由素数定理和分部求和，它对 $`N`$ 的贡献趋于 $`L-u`$。因 $`t_p\to0`$ 且 $`p\to\infty`$ 一致成立，其在 (2) 中贡献趋于 $`c(L-u)`$。故实现 $`c(L+u-2S)`$。参数域由一条连续非负曲线及其下方至横轴的线段组成，是连通的。所得值因而填满 (6)。

## 6. 核验范围

[RatioEdge.lean](../lean/RatioEdge.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.RatioEdge.relative 核验非负实数变量的局部有理恒等式，defect、repeated 在二元误差界假设下控制有限和及重复移位，split 核验系数分拆，gap、strictGap 核验 (5) 主项的符号。算子展开、渐近式及区间实现均为纸面推导。

这里仍只计算了主弧。原题需要对同一整数的真实中心配对减去真实移位平均给出下界。
