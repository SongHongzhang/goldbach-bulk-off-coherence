# 440 · 把实际主弧写进两份符号的耦合

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightPipit.lean)

[439](439-height-linnet.md) 要看分组读数的大小，并在外面扣除主弧。现在只比较每侧的两个整数，构造两份高度相关的符号，使同向概率与一半之差直接测到**扣完主弧**的量。生成符号不需要查询哪些位置是素数。

## 1. 主弧矩阵

沿用 439 的 $`H,h,N,V,w`$。改用区间 $`I=[-n,2n]\cap\mathbb Z`$，两端全部补零。定义

```math
 a_i=w(i),\qquad b_{\delta,i}=w(n+\delta-i),\qquad
 c=b_0-\frac1N\sum_{\delta\in V}b_\delta,\qquad
 P_{ij}=\int_{\mathfrak M_n}\cos(2\pi(i-j)t)\,dt.
```

$`\mathfrak M_n`$ 是题面的实际主弧与单位区间的交。用全圆内积与主弧内积，按 [001 第 1 节](001-multiples-of-six.md) 得

```math
 \langle a,c\rangle=\Delta C_*,\quad
 \langle a,Pc\rangle=\Delta M,\quad
 J(n)=\langle a,(1-P)c\rangle+O(n/H). \qquad (1)
```

这里 $`1`$ 作用于矩阵时指单位阵。对任意实向量，主弧上的平方积分介于零与全圆平方积分之间，故 $`0\le P\le1`$，不假设它是投影。特别地

```math
 \sum_jP_{ij}^2\le P_{ii}=|\mathfrak M_n|\ll H^4/n,\quad
 \|a\|^2,\|c\|^2=nH+O(n),\quad
 \langle a,Pa\rangle,\langle c,Pc\rangle\ll nh .
```

中间一组沿用 439 第 3 节，扩大区间只补回端部，移位差的上筛不变。末组用 [107 式 (2)](107-marked-paths.md) 的一根情形，反射移位的指数和模长与原和一样。由 003 上筛及 Cauchy，$`|\langle a,c\rangle|+|\langle a,Pc\rangle|\ll nh`$。

## 2. 少量翻转

先取各位置完全独立的均匀符号 $`\epsilon_i`$。令 $`d=n^{-1/3}`$，若 $`\|P\epsilon\|_\infty>d`$，直接取 $`\eta=\epsilon`$。这件事的概率至多

```math
 2|I|\exp(-d^2/(2|\mathfrak M_n|)),
```

由逐行的指数矩估计 $`\cosh x\le\exp(x^2/2)`$ 和并集界得到。其余时候给定 $`\epsilon`$，各坐标独立，置

```math
 m_i=(1-d)\epsilon_i-(P\epsilon)_i,\qquad
 \mathbb P(\eta_i=-\epsilon_i\mid\epsilon)=(1-\epsilon_i m_i)/2\le d .
```

因 $`|m_i|\le1`$，上式确实定义概率，条件均值为 $`m_i`$，条件方差至多 $`4d`$。不要求第二份符号的无条件分布为独立均匀分布。

令 $`X=\epsilon\cdot a,Y=\eta\cdot c`$。两次分别只看正负。按 439 第 1 节，左边是两份系数公因数的比较，右边先乘以 $`N`$，用整数重数 $`N\eta_{n-t}-\sum_{\delta\in V}\eta_{n+\delta-t}`$ 判定端点 $`t`$ 属于哪一组及出现几次。两侧原始对数高度分别为 $`O(nH),O(nNH)`$。约定同向为 $`XY>0`$，平局不计。

## 3. 从条件均值到同向概率

记 $`z=((1-d)1-P)c`$，$`Y_0=\epsilon\cdot z`$。在通过第 2 节检查的符号上，$`Y_0`$ 就是条件均值。由上一节和 $`P^2\le P`$，

```math
 \|z\|^2=nH+O(nh),\quad
 \|z\|_\infty\le 2H+\sqrt{|\mathfrak M_n|}\|c\|\ll H^{5/2}.
```

取 $`s=H^{-3}`$。条件方差界给出 $`|Y-Y_0|>s\|z\|`$ 的概率为 $`O(d/s^2)`$ 加前述极小概率。

给出所用的正态近似细节。把 $`(X/\|a\|,Y_0/\|z\|)`$ 写成 $`\sum_i u_i\epsilon_i`$。则 $`\sum_i\|u_i\|^2=2`$，$`\max_i\|u_i\|\ll H^2/\sqrt n`$。每次把一个符号换成独立标准正态，固定其余项。用二阶 Taylor 展开，常数、一次和二次项在期望中相同。故对三阶导数有界于 $`O(s^{-3})`$ 的平滑函数，总误差

```math
 \ll s^{-3}\sum_i\|u_i\|^3\ll s^{-3}H^2/\sqrt n .
```

对各象限用每个坐标上宽度 $`s`$ 的光滑阶跃函数乘积从内外夹住，阶跃可由固定光滑概率密度在单位区间积分后缩放得到。正态边际落在边界条带的概率为 $`O(s)`$。同法估计 $`|Y_0|\le s\|z\|`$ 的概率。其外若翻转误差不超过上界，第二个符号不会变。因此若 $`p_n=\mathbb P(XY>0)`$，$`r=\langle a,z\rangle/(\|a\|\|z\|)`$，有

```math
 p_n=\frac12+\frac{\arcsin r}{\pi}+O(H^{-3}).
```

最后用二维标准正态的方向均匀性，夹角 $`\arccos r`$ 给出的两块异向扇区总角度是该角的两倍。

## 4. 所缺的偏差方向

由 (1)，$`r=O(h/H)`$，$`\langle a,z\rangle=J(n)+O(n/H+dnh)`$。用 $`\arcsin r=r+O(|r|^3)`$，有

```math
 \boxed{\pi H(p_n-1/2)=J(n)/n+O(h^2/H).} \qquad (2)
```

于是下列条件足够，仍需对每个充分大偶数证明。

```math
 \boxed{p_n\ge\frac12-\frac1{2304\pi H}.} \qquad (3)
```

翻转概率小，不能据此把两份符号直接视为相同。许多很小的条件偏移加在一起，正好贡献了 (1) 的主弧差。下一步尝试保留两边各自的独立均匀分布，并让耦合在交换两边后不变，以便对同向事件作对称比较。

Lean 核验转置求和、翻转概率、条件噪声、平方范数、符号不变条件及最终余量。主弧矩阵、随机耦合、正态近似和渐近归约仍为纸面结果。
