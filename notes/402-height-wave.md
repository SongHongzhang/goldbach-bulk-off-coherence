# 402 · 两个不同的系数共用一次主弧分解

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightWave.lean)

[401](401-height-wick.md) 的余类乘积可以换成每个和数自己的参照。下面在 [095](095-half-arc.md) 的 Dirichlet GRH 输入下，先证明一条混合均方估计。关键在于两端的指数衰减不同，乘起来却只依赖和数。

## 1. 混合均方

沿用 401 的区间和 $`h,t`$。对正整数 $`u,v`$ 写

```math
 R_{u,v}(w)=\sum_{uj+vl=w,\ j,l\ge1}\Lambda(j)\Lambda(l),
 \qquad L_0=\exp(10t^2).
```

若 $`(u,v)=1,\ uv\le L_0`$，则一致有

```math
 \sum_{\substack{X/2\le w\le5X/2\\(w,uv)=1}}
 \left|R_{u,v}(w)-\frac{w}{uv}\mathfrak S(wuv)\right|^2
 \ll_\epsilon X^{19/8+\epsilon}. \qquad (1)
```

$`\mathfrak S`$ 为 [004](004-truncation.md) 的完整奇异级数，奇数处为零。用 [Zhou 等定理 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=2) 的 $`u=v=1`$ 情形，见 [096](096-step-recovery.md)。下文 $`o(1)`$ 在指数上允许任意小正损失。无需将二次卷积的近似开平方。

## 2. 单端在小弧外的四次矩

写 $`e(x)=\exp(2\pi i x)`$。令 $`\mathcal M(P)`$ 为既约分数 $`a/q`$、$`q\le P`$ 周围半径 $`P/(qX)`$ 的圆弧并集。定义

```math
 S_k(\theta)=\sum_{l\ge1}\Lambda(l)e^{-kl/X}e(l\theta),
 \quad F_k(\theta)=\sum_{w\ge1}w e^{-kw/X}e(w\theta),
 \quad 1\le k\le L_0 .
```

定理 1.1 按二进段求和后，由 Parseval 得

```math
 \int |S_k^2-D_k|^2\le X^{19/8+o(1)},
 \qquad D_k=\sum_{w\ge1} w\mathfrak S(w)e^{-kw/X}e(w\theta).
```

这里衰减平方不超过 $`e^{-2w/X}`$。按 Ramanujan 和展开 $`D_k`$，每个 $`a/q`$ 放置核 $`F_k(\theta-a/q)`$，系数为 $`\mu^2(q)/\varphi(q)^2`$。略去 $`q>\sqrt X`$ 的平方积分代价至多 $`X^{2+o(1)}`$。确实，对 $`w\le X\log^2 X`$，由 $`|c_q(w)|\le(q,w)`$ 及约数展开，

```math
 \sum_{q>\sqrt X}\frac{(q,w)}{\varphi(q)^2}
 \le X^{-1/2+o(1)} .
```

逐个 $`d\mid w`$ 求 $`d\sum_{d\mid q,\ q>\sqrt X}q^{-2+\epsilon}`$ 即可。更大的 $`w`$ 用同法从 1 开始求和，只付约数函数乘小幂，指数衰减足够。这也说明了交换求和的依据。

以下估计也适用于每个核系数的绝对值至多 $`q^{-2}X^{o(1)}`$ 的情形。对 $`q\asymp Q\le\sqrt X`$，分数间距至少为常数倍的 $`Q^{-2}`$。几何级数给出 $`|F_k(\theta)|\ll X^2/(1+X\|\theta\|)^2`$，这里用到最近整数距离。故该段的绝对值之和的上确界至多 $`X^{2+o(1)}/Q^2`$，积分至多 $`X^{1+o(1)}`$。若 $`q\le P`$ 且每个核只保留其弧外部分，上确界还可乘 $`O(Q/P)`$，因为从距离 $`P/(2QX)`$ 起每个长度 $`1/X`$ 的距离段只有有界个分数。积分同样多省 $`Q/P`$。因此删掉各自弧内部分后，连同 $`P< q\le\sqrt X`$ 的完整核，用上确界乘积分并在段间取三角不等式，平方积分至多 $`X^{3+o(1)}/P^2`$。

取 $`P_0=X^{5/16}`$ 得

```math
 \int_{\mathcal M(P_0)^c}|S_k|^4\le X^{19/8+o(1)}. \qquad (2)
```

## 3. 合并两端

改取 $`P=X^{1/3}`$。若 $`k\alpha`$ 落入上一节小弧，拉回分母至多 $`kq\le kP_0\le P`$，半径为 $`P_0/(kqX)`$，约分后仍在 $`\mathcal M(P)`$ 内。乘以整数保持圆周均匀测度。由 (2) 及 Cauchy，$`S_u(u\alpha)S_v(v\alpha)`$ 在共同弧外的平方积分至多 $`X^{19/8+o(1)}`$。

在互不相交的共同弧上写 $`\alpha=a/q+\beta/X`$，$`B=1+|\beta|,\ q_k=q/(q,k)`$。有

```math
 S_k(k\alpha)=
 \frac{\mu(q_k)}{\varphi(q_k)}
 \frac{X}{k(1-2\pi i\beta)}+O\left(X^{1/2+o(1)}\sqrt{qB}\right). \qquad (3)
```

说明 [095 第 2 节](095-half-arc.md) 换指数权的细节。模 $`q_k`$ 的特征展开系数绝对和至多 $`\sqrt{q_k}`$，去掉非单位及换本原特征的误差每次为对数幂。置 $`z=k(1-2\pi i\beta)/X`$。对每条本原特征作 Mellin 反演，被积函数为 $`-\Gamma(s)z^{-s}L'/L(s,\chi)`$。从实部 2 移到 $`1/10`$，主特征在 1 处贡献 $`1/z`$。沿用 [091](091-wide-spectrum.md) 的避零高度 $`\asymp X^4`$ 与对数导数估计。在固定实部 $`\sigma\in[1/10,2]`$，

```math
 |\Gamma(\sigma+i\tau)z^{-\sigma-i\tau}|
 \ll (X/(kB))^\sigma (1+|\tau|)^{\sigma-1/2}
 e^{-c|\tau|/B}.
```

故横边与高尾可忽略。每单位高度有对数级个零点，GRH 给零点和上界 $`X^{o(1)}(X/(kB))^{1/2}B`$。左线的对数导数为对数级，积分至多 $`X^{o(1)}(X/(kB))^{1/10}B^{3/5}`$，也在预算内。主特征展开系数即 (3) 的算术因子。

极点项至多 $`X^{1+o(1)}/(qB)`$。乘积中一端取误差的交叉项，平方积分至多

```math
 X^{2+o(1)}\sum_{q\le P}\int_0^{P/q}\frac{d\beta}{1+\beta}
 \le X^{7/3+o(1)} .
```

双误差的平方积分至多 $`X^{1+o(1)}\sum_{q\le P}q^3(P/q)^3=X^{7/3+o(1)}`$。两个估计都已计入分子个数和 $`d\alpha=d\beta/X`$。

## 4. 极点乘积对应的和数

$`X^2/(1-2\pi i X\theta)^2`$ 周期化恰为 $`F_1`$，可直接对 $`x e^{-x/X}\mathbf1_{x>0}`$ 作 Fourier 反演。弧内换成周期核仅增加 $`O(1)`$ 的核误差。乘积对应的核系数为

```math
 \frac{1}{uv}\frac{\mu(q_u)\mu(q_v)}{\varphi(q_u)\varphi(q_v)} .
```

其绝对值至多 $`X^{o(1)}/q^2`$，因为 $`(q,u)(q,v)\le uv`$。由第 2 节，补齐各自弧外和余下分母至 $`\sqrt X`$ 的平方积分代价至多 $`X^{7/3+o(1)}`$。在所需的和数上恰有

```math
 c_q(w)\frac{\mu(q_u)\mu(q_v)}{\varphi(q_u)\varphi(q_v)}
 =\frac{\mu^2(q)c_q(wuv)}{\varphi(q)^2}.
```

若 $`q`$ 含平方，一端保留该平方。若 $`p\mid uv`$，恰一端约去 $`p`$ 且 $`c_p(w)=-1`$，两侧局部值都为 $`1/(p-1)`$。其余素数处不变。补齐 $`q>\sqrt X`$ 用第 2 节的约数界，变量改为 $`wuv`$。混合卷积系数为 $`e^{-w/X}R_{u,v}(w)`$，故 Parseval 和区间上的衰减下界给出 (1)。

这一步保留了误差的平方和。它还没有把 [401](401-height-wick.md) 的端点截断、预筛和取整放回来。下一步要在同一个例外集之外控制所有乘法相位，并单列例外集内的方向。

Lean 核验互素分支、指数权、局部因子、有限四次矩、尾项代数、指数及计数步骤。均方定理、GRH 下的移线、Fourier 分析及 (1) 是纸面推导。