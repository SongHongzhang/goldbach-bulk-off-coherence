# 101 · 在两个窄角区间内同时检验一对移位

2026-12-14 · [题面](../README.md) · [移位比](100-shift-ratio.md) · [Lean](../lean/PhaseBox.lean)

给定一个充分大的偶数 $`m\in[n,2n]`$，沿用第 100 篇的 $`H,h,L,D`$。令 $`u_\pm=m\pm2^j`$，

```math
 \delta_j=D(m)-\tfrac12(D(u_+)+D(u_-)).
```

下面将 $`\delta_j`$ 写成一个加权和，权非负，只用约 $`q n^{-3/10}`$ 个乘积特征。对同一步长有四个互不相交的选择。代价是对留下的系数加权，单个权可达 $`O(n^{3/10})`$。

## 1. 三个有理点

取 $`1\le j<L`$ 且 $`j\ne\nu_2(m)`$，至多漏两个步长。对整数 $`a,b`$ 有

```math
 m(u_+/m)^a(u_-/m)^b\in\mathbb Z
 \quad\Longleftrightarrow\quad
 (a,b)\in\{(0,0),(1,0),(0,1)\}.\qquad (1)
```

两个移位的 2 进赋值都等于 $`\min(j,\nu_2(m))`$。其奇部均大于 1，各自与 $`m`$ 互素，且彼此互素，因为两移位之差为 $`2^{j+1}`$。分别取这两个奇部的一个素因子，在 (1) 左侧取赋值，得到 $`a,b\ge0`$。

若 $`m`$ 有奇素因子，在该素数取赋值得 $`a+b\le1`$。若 $`m=2^s`$，则 $`s\ge2L>2j`$，必须有 $`s-(s-j)(a+b)\ge0`$，仍给出 $`a+b\le1`$。反向直接代入。

## 2. 在有限群上排除其余频率

取素数 $`n< q\le2n`$，删去整除中心或任一移位的模数。令 $`M=\lfloor n^{4/25}\rfloor`$，窗口 $`I=\{w\in\mathbb N:|w-m|\le3\sqrt n\}`$。除比例 $`O(n^{-1/50+o(1)})`$ 的模数外，对全部上述 $`j`$ 及 $`|a|,|b|\le M`$，有

```math
 w\in I,\quad w\equiv m(u_+/m)^a(u_-/m)^b\bmod q
 \quad\Longrightarrow\quad w=m(u_+/m)^a(u_-/m)^b.\qquad (2)
```

事实上清分母后，非零整数差的绝对值至多 $`n^{O(M)}`$，只有 $`O(M)`$ 个大于 $`n`$ 的素因子。对 $`O(H\sqrt n M^2)`$ 种选择求并，除以素数个数即可。此处 $`q`$ 比窗口长，与第 100 篇的大窗口不同。

取任意复数列 $`f`$，支撑在 $`I`$，满足 $`\max |f|\le n^{o(1)}`$。定义

```math
 c_f(\eta)=\frac1{q-1}\sum_{w\in I}f(w)\eta(w),\quad
 z_\pm(\eta)=\overline\eta(u_\pm/m)=e(x_\pm),\quad
 e(x)=\exp(2\pi\mathrm i x).
```

所有特征在非单位上取零。由正交性，$`\sum_\eta c_f(\eta)\overline\eta(m)z_+^a z_-^b`$ 在 (1) 的三个频率上依次等于 $`f(m),f(u_+),f(u_-)`$，其余截断内频率上恒为零。这一步对所有 $`f`$ 同时成立。

## 3. 缩窄两个角区间

固定非负、偶、光滑且积分为 1 的函数 $`\rho`$，支撑在 $`(-1,1)`$ 内。用 $`\rho_\lambda`$ 表示 $`\lambda^{-1}\rho(x/\lambda)`$ 的周期化，取 $`\lambda=n^{-3/20}`$。对任意两个圆周坐标 $`\theta_\pm`$，定义

```math
 F_\theta(\eta)=\rho_\lambda(x_+-\theta_+)\rho_\lambda(x_--\theta_-).
```

则一致有

```math
 \begin{aligned}
 \sum_\eta c_f(\eta)\overline\eta(m) F_\theta(\eta)
  &= f(m)+\widehat\rho(\lambda)
   \big(e(-\theta_+)f(u_+)+e(-\theta_-)f(u_-)\big)\\[3pt]
  &\quad+ O_A(n^{-A}).
 \end{aligned}\qquad (3)
```

这里 $`A>0`$ 任意固定，Fourier 变换采用负号。确实，每个系数为 $`e(-a\theta_+-b\theta_-)\widehat\rho(\lambda a)\widehat\rho(\lambda b)`$。因 $`\lambda M\asymp n^{1/100}`$，截断外系数绝对值之和任意省幂，足以吸收 $`\sum|c_f|\le\sum|f|`$。截断内用 (1) 和 (2)。

令 $`f`$ 只在 $`m`$ 取 1，得全体特征上的 $`F_\theta`$ 均值为 $`1+O_A(n^{-A})`$。结合 $`\|F_\theta\|_\infty\ll\lambda^{-2}`$，支撑至少有常数倍的 $`q\lambda^2`$ 个特征。另取一个在 $`[-1,1]`$ 上不小于 1 的固定非负光滑紧支撑函数，对两个坐标使用它的缩放，照上法求平均，得两个角区间内至多 $`O(q\lambda^2)`$ 个特征。

## 4. 相同角区间内的两种符号

取 [016](016-paired.md) 的权

```math
 P(x)=\mathbf1_{x\ {\rm prime}}\log x,\quad
 E(x)=\mu^2(x)\sum_{d\mid x}\mu(d)(\log x-2\log d)_+-P(x),\quad
 G=(P-E)/2 .
```

用 097 的窗口 $`W`$，现在宽度为 $`\sqrt n`$。对 $`X,Y\in\{P,E\}`$，令

```math
 f_{XY}(w)=W((w-m)/\sqrt n)
       \frac{(X*Y)(w)-w\mathfrak S(w)}n,\quad
 f_G(w)=W((w-m)/\sqrt n)\frac{(G*G)(w)}n .
```

正整数上的星号表示加法卷积。由约数界，以上数列都满足第 2 节的大小限制。由 016 式 (2)、(3)，在 $`w=m,u_+,u_-`$ 上有

```math
 f_{PP}(w),\ f_{EE}(w),\ -f_{PE}(w),\ f_G(w)
 \quad\text{均为}\quad D(w)+O(H^{-0.08}).
```

这里补高次素数幂只花费 $`O(n^{-1/2}H^2)`$。取 $`\theta_+,\theta_-`$ 各自独立地等于 $`1/3`$ 或 $`-1/3`$，两个余弦都等于 $`-1/2`$。写 $`T_j(f,\theta)`$ 为 (3) 左端的实部。由于 $`\widehat\rho(\lambda)=1+O(\lambda^2)`$，得到

```math
 T_j(f_{PP},\theta),\quad T_j(f_{EE},\theta),\quad
 -T_j(f_{PE},\theta),\quad T_j(f_G,\theta)
 \quad\text{均为}\quad \delta_j+O(H^{-0.08}).\qquad (4)
```

$`G`$ 这一项可以直接写成 [097](097-jacobi-prune.md) 的非主 Jacobi 和。将 $`B_q[m;a]`$ 中的两端改为 $`G`$，宽度改为 $`\sqrt n`$，按乘积特征展开，记系数为 $`c_G'(\eta)`$。对任意单位 $`a`$，该和与 $`\sum_{w\equiv a}f_G(w)`$ 之差为 $`O(n^{-1/2+o(1)})`$。事实上窗口内有 $`O(n^{3/2})`$ 个输入对，核的各修正项逐项有 $`O(1/q)`$ 因子。被删的非单位输入中，给定一端为 $`q`$ 的倍数只有有界多种选择，另一端受同余与窗口限制至多一种。两端权均为 $`n^{o(1)}`$，总和另除以 $`n`$。因 $`F_\theta`$ 的 Fourier 系数绝对值总和为 $`O(\lambda^{-2})`$，将 $`c_{f_G}`$ 换成 $`c'_G`$ 的代价至多 $`n^{-1/5+o(1)}`$。故 (4) 中最后一个结论仅用非主 Jacobi 和也成立。

## 5. 如果指定中心违反原题

由 [096 式 (2)](096-step-recovery.md)，若 $`m`$ 违反原题，则 $`\delta_j`$ 的全体平均至多 $`-1/1152+o(1)`$。由 [003](003-energy.md) 的上界，$`|\delta_j|\ll h`$，漏掉两步的代价为 $`O(h/H)`$。因此至少有 $`\gg L/h`$ 个合格步长满足 $`\delta_j<-1/1728`$。对第 2 节保留的每个 $`q`$ 和这些步长，每步四组互不相交的角区间都必须同时满足

```math
 T_j(f_{PP},\theta),\ T_j(f_{EE},\theta),\ T_j(f_G,\theta)<-1/2304,
 \qquad T_j(f_{PE},\theta)>1/2304 .
```

这也说明 [002](002-pair-model.md) 改权检验的边界。取 $`n=m`$ 为 6 的倍数，按 002 改动高素数，保留其余素数的权及原来的 $`E`$。三个落点上，补回不在高素数集合中的输入只花费 $`O(n^{-1/2}H^2)`$ 的归一化误差。由 002 的模型和 (3)，改权后的 $`T_j(f_{PP},\theta)`$ 减去不动的 $`T_j(f_{EE},\theta)`$ 等于 $`-R_\Lambda(m)/n+o(1)`$。当真实中心卷积本来就很小时，这个比较无法排除负偏差。四组检验来自同一批卷积系数，不能把它们当成独立随机事件。

## 6. 核验范围

[PhaseBox.lean](../lean/PhaseBox.lean) 沿用 [009](009-marks.md) 的环境，严格核验只用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.PhaseBox.localBound | 从有理幂积等于自然数推出逐素数赋值不等式 |
| BOC.PhaseBox.isolate | 在第 1 节所需的三组赋值条件下，整数指数只能为列出的三对 |
| BOC.PhaseBox.budget | 并集界及截断边长的有理指数核算 |

选取三个素数、Fourier 估计及 016 的渐近式仍为纸面输入或推导。尚缺对所有指定中心的带符号下界。下一步检验同一批特征能否同时控制更多步长。
