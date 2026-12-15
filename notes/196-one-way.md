# 196 · 单向外推的距离和配对尾的代价

2026-12-16 · [题面](../README.md) · [上篇](195-edge-sample.md) · [Lean](../lean/OneWay.lean)

[195](195-edge-sample.md) 的二项式外推逐对恢复原窗。下面放开采样点和系数，只保留单向缩放、整段逼近及系数总量三个条件。结论不需要 GRH。

## 1. 多远的样本还能用

仍记 $`H=\log n,h=\log H,k=\log h,T=Ck`$。取任意固定 $`A,\beta>0`$。允许采样点及复系数依赖 $`n,v`$。对有限和要求

```math
 P(s)=\sum_j c_j e^{-\lambda_j s},\qquad
 \lambda_j\ge D\ge0,\quad \sum_j |c_j|\le H^A,\quad
 |1-P(\mathrm it)|\le H^{-\beta}\quad(|t|\le 2T).
 \qquad (1)
```

则

```math
 \limsup_{n\to\infty}\frac{TD}{h}
 \le\frac{A}{2\tan(\pi\beta/(2(A+\beta)))}.
 \qquad (2)
```

这是必要条件，未证明常数最优。[195](195-edge-sample.md) 在某些固定参数下达到 $`D\asymp h/T`$。

事实上，按 [151 第 5 节](151-band-gap.md) 在右半平面估计 $`1-P`$ 的对数模。令 $`\omega(s)`$ 为 $`[-2\mathrm iT,2\mathrm iT]`$ 的调和测度，则

```math
 |1-P(s)|\le H^{-\beta\omega(s)}(1+H^A)^{1-\omega(s)}.
 \qquad (3)
```

任取 $`0<\rho<2\tan(\pi\beta/(2(A+\beta)))`$。在 $`s=\rho T`$ 有 $`\omega=(2/\pi)\arctan(2/\rho)>A/(A+\beta)`$。故 $`|P(\rho T)|\ge1/2`$，而它不超过 $`H^A e^{-\rho TD}`$。取对数再让 $`\rho`$ 逼近上端即得 (2)。

## 2. 不同的系数仍会恢复同一批素数对

用 [185](185-odd-window.md) 或 [190](190-poisson-gap.md) 的窗，令 $`C`$ 足够大，使两条反演线上 $`3T/4`$ 以外的绝对积分小于任意指定的 $`H`$ 负幂，所需幂次由 $`A,\beta`$ 确定。令 $`x\ge y>0,F_\lambda=e^\lambda w(xe^\lambda)w(ye^\lambda)`$。则

```math
 \left|F_0-\sum_j c_j F_{\lambda_j}\right|
 \ll x^{-2}y^{-1/2}H^{-\beta+o(1)} .\qquad (4)
```

用 195 的双重 Mellin 反演，差因子为 $`1-P(3/2+\mathrm i(t+s))`$。两条虚部各不超过 $`3T/4`$ 时，到上下端的距离至少为 $`T/2`$，由 Poisson 密度积分得 $`1-\omega=O(1/T)`$。代入 (3) 并吸收 $`\log^2(2+T)`$ 得 (4)。盒外直接用 $`1+H^A`$。

对模 $`2v`$ 的非零差层和奇数倍和层，(4) 乘两端对数再除以 $`v`$ 后，即使对所有配对取绝对误差求和仍是 $`o(1)`$。为允许很小的 $`\beta`$，补充求和细节。

* 如 195，取 $`2^{i-1}\le x\le2^i,\ i\ge0`$。当 $`2^i>H^{10}`$ 时，按整数求和已得到 $`\sum 2^{-i/2}(H+i)^2=o(1)`$。其余组若 $`y<H^{-8}`$，小端权 $`y^{-1/2}`$ 按整数求和为 $`O(v H^{-4})`$，每个小端有 $`O(2^i)`$ 个大端，故余下的组求和也只损失 $`O(H^{-2})`$。
* 剩下把小端再分为 $`Y/2\le y\le Y`$，其中 $`H^{-8}\le Y\le2^i`$ 取二的幂。每组有 $`O(2^i)`$ 个和数或非零差数 $`l`$。固定一个时，对小端在长度 $`Yv`$ 的区间用 [003](003-energy.md) 与 [185](185-odd-window.md) 的二元筛。筛限取 $`(Yv)^{1/16}`$，区间对数与 $`H`$ 同阶，$`|l|/\varphi(|l|)\ll h`$，得 $`O(Yvh/H^2)`$ 对。乘上权和对数、除以 $`v`$ 后，总和至多为 $`O(h\sum_i 2^{-i}\sum_{Y\le2^i}\sqrt Y)=O(h)`$。

所以仅凭 (1) 已足以推出逐对恢复，包括和为 $`v`$ 的那一层。这里用的是频率区间上的一致误差，单独在真实零点差上逼近时未得到此结论。

## 3. 逐尺度取绝对值会付出正幂

进一步假设 $`D\ge d h/T`$，其中 $`d>0`$ 固定。取第 1 节任一允许的 $`\rho`$。取固定 $`L>A/\rho+1`$。在 $`P(\rho T)`$ 中，$`\lambda_j>Lh/T`$ 的部分绝对和至多为 $`H^{A-L\rho}=o(1)`$。因此

```math
 \sum_{\lambda_j\le Lh/T}|c_j|\ge \tfrac14 e^{\rho TD}.
```

对上述窗族有下界 $`w(e^{Lh/T})\ge H^{-o(1)}`$，证明见下一节。由于 $`w`$ 非增且非负，任取 $`0<x,y\le1`$，有

```math
 \sum_j |c_j|F_{\lambda_j}
 \ge H^{\rho d-o(1)}.
 \qquad (5)
```

故在和为 $`v`$ 的单位素数对上，逐尺度的绝对估计至少为真实无窗配对量的 $`H^{\rho d-o(1)}`$ 倍。由 195 第 3 节，沿某些偶数这会产生正幂损失。并未假设每个偶数都有足够多配对。

## 4. 实窗尾为何不会更小

记 $`\alpha`$ 为 185 核中使用的 40 或 190 中替换它的固定常数，$`r=\lceil C_1 k\rceil`$。核为 $`c_r\phi(u)^2(\sin u/u)^{2r}`$，其中 $`c_r\gg1`$，因为未归一化的积分至多为 $`\int\phi^2`$。取 $`U=Lh/T-\log b`$。只须估计 $`[U,U+2\pi]`$ 上的积分。

置 $`z=\alpha u`$。在逆 Fourier 积分中换元 $`x=e^{t/\alpha}`$，则 $`\phi(u)`$ 等于下式乘一个固定正数，

```math
 \int_0^\infty e^{-(x+1/x)/2}x^{\mathrm iz-1}\,dx
 =\frac{1}{2\pi\mathrm i}\int_{(1)}
 \Gamma(s)\Gamma(s+\mathrm iz)2^{2s+\mathrm iz}\,ds .
```

等号来自对 $`e^{-1/(2x)}`$ 作 Mellin 反演。移到实部 $`-1/2`$，经过 $`0,-\mathrm iz`$，留数和为 $`2\Re(2^{\mathrm iz}\Gamma(\mathrm iz))`$。由 Stirling 估计，新线误差为 $`O(e^{-\pi z/2}\log(2+z)/z)`$。确实，提出指数后只需在整条实轴积分 $`((1+|t|)(1+|t+z|))^{-1}`$，在两个中心的中点拆分即可。再对留数用 Stirling 公式，得到某个常数 $`c>0`$ 使

```math
 \phi(u)=c\,e^{-\pi z/2}z^{-1/2}
 \big(\cos(z\log(2z/e)-\pi/4)+o(1)\big).
```

长为 $`2\pi`$ 的区间内有一段固定正长度使 $`|\sin u|\ge1/2`$。这段上余弦相位的导数一致为 $`\asymp\log U`$，故余弦绝对值至少 $`1/2`$ 的子集测度有正常数下界。积分即得

```math
 w(e^{Lh/T})\ge \exp(-O(U+r\log U))=H^{-o(1)},
```

因为 $`U\asymp h/k`$ 且 $`k^2=o(h)`$。这个下界只用于 (5)，不用于 (2) 和 (4)。

[OneWay.lean](../lean/OneWay.lean) 在 [009](009-marks.md) 的严格环境通过 7 条声明，仅使用标准三公理。核验了调和测度阈值、实点模长及距离界、近段质量和非负权乘积估计的有限步骤。复分析、筛、实窗下界为纸面推导。原命题的有向下界仍待证明。
