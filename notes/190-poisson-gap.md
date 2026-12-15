# 190 · 插值点决定能删去的零点间距

2026-12-16 · [题面](../README.md) · [正投影](189-positive-gap.md) · [Lean](../lean/PoissonGap.lean)

[189](189-positive-gap.md) 用有界乘子删去了一段随 $`n`$ 缩短的间距。现在允许乘子增长到 $`H^\varepsilon`$，其中 $`H=\log n`$。固定任意小的 $`\varepsilon>0`$，就可以删去固定宽度的间距，并保持 $`O(\log\log\log n)`$ 的零点截高。下面算出在整段上统一压低乘子时能达到的半宽上确界。**保留项的有向下界仍然未知。**

## 1. 半宽与乘子大小的关系

仍假设 Dirichlet GRH。用 189 的正投影、$`b=5/4`$ 和有限主弧 $`G_v`$，写 $`h=\log H,k=\log h`$。取固定 $`\beta\ge2`$，要求整个虚轴与指定段分别满足

```math
 |\mathcal P(\mathrm it)|\le H^\varepsilon,\qquad
 |\mathcal P(\mathrm it)|\le H^{-\beta}\quad (|t|\le B).
 \qquad (1)
```

乘子来自单向缩放，即 $`\mathcal P(s)=1+\sum_j p_j e^{-\lambda_j s}`$ 是有限和，$`\lambda_j>0`$。要求 $`\mathcal P(1)=G_v/A`$，其中 $`A=(v/\varphi(v))W(1)^2`$。在这个类中，固定半宽的上确界是

```math
 B_*=\tan\left(\frac{\pi\varepsilon}{2(\beta+\varepsilon)}\right).
 \qquad (2)
```

若只允许 $`\lambda_j=j\ell`$，其中 $`q=e^{-\ell}\in(0,1)`$ 固定，上确界是

```math
 B_q=\frac2\ell\arctan\left(\frac{1-q}{1+q}B_*\right).
 \qquad (3)
```

例如原尺度 $`q=1/4`$、$`\beta=8`$ 时，当 $`\varepsilon\downarrow0`$，半宽上确界等价于 $`3\pi\varepsilon/(40\log4)`$。常数依赖固定参数及离上确界的距离。这里不声称端点可达。

对任意 $`0<B<B_q`$，下文构造实多项式 $`P`$，$`\mathcal P(s)=P(q^s)`$。取 $`N=O(h)`$，$`x=vq^N`$，$`M_v(t)=e^{\mathrm iN\ell t}P(e^{-\mathrm i\ell t})`$。有 $`0\le M_v\le H^\varepsilon`$。用 [185](185-odd-window.md) 的窗族，按第 4 节选择常数，令 $`z_r=x^{\mathrm i\gamma_r} W(1/2+\mathrm i\gamma_r)`$。定义

```math
 Y_v(B)=\frac{2}{\varphi(2v)}
 \sum_{\substack{\chi\bmod 2v\\\chi(v-1)=1}}
 \Re\sum_{\substack{|\gamma_r|,|\gamma_s|\le Ck\\|\gamma_r-\gamma_s|>B}}
 z_r\overline{z_s} M_v(\gamma_r-\gamma_s).
```

零点取自诱导本原特征，按重数计。对中心与所有题面移位一致有

```math
 Y_v(B)=R(v)/v-G_v+o(1),\qquad
 J(n)/n=Y_n(B)-A_nY_v(B)+o(1).
 \qquad (4)
```

这里 $`A_n`$ 表示题面的移位平均。若某个固定 $`\eta>0`$ 使右侧之差在每个充分大的偶数上至少为 $`-1/1152+\eta`$，即可合并到原命题。

## 2. 为什么不能再宽

由 [001 第 2 节](001-multiples-of-six.md) 非负展开的常数项、[188 第 2 节](188-three-phase.md) 和 $`W(1)\to b`$，有 $`1/h\ll G_v/A\ll1`$。因而 $`\log|\mathcal P(1)|\ge-o(h)`$。在右半平面按 [151 第 5 节](151-band-gap.md) 取对数模的次平均。点 1 所见的虚轴段 $`[-\mathrm i B,\mathrm i B]`$ 的调和测度为 $`w=(2/\pi)\arctan B`$，故

```math
 -o(h)\le -\beta h w+\varepsilon h(1-w).
 \qquad (5)
```

这就给出 (2) 的上界。对于等距缩放，若 $`\ell B\ge\pi`$，要求已覆盖整个单位圆，与 $`P(0)=1`$ 矛盾。否则令 $`\alpha=\ell B`$，在圆盘内点 $`q`$ 对 $`P`$ 作同样估计。此时把 (5) 的 $`w`$ 换成

```math
 w_q=\frac{1}{2\pi}\int_{-\alpha}^{\alpha}
 \frac{1-q^2}{1-2q\cos u+q^2}\,du
 =\frac2\pi\arctan\left(\frac{1+q}{1-q}\tan\frac{\alpha}2\right).
```

代换 $`y=\tan(u/2)`$ 即得最后一式。这给出 (3) 的上界，比在圆心使用次平均更强。因 $`(1-q)/(1+q)=\tanh(\ell/2)`$，当 $`\ell\downarrow0`$ 时 $`B_q\to B_*`$。故证明两式的下界只需对任一严格满足 $`(\beta+\varepsilon)w_q<\varepsilon`$ 的固定弧作构造。

## 3. 同时截断函数和倒数

先构造一个实系数多项式 $`g`$ 和常数 $`d>0`$，使

```math
 \Re g(e^{\mathrm i u})\le \varepsilon/2-2d,\qquad
 \Re g(e^{\mathrm i u})\le-\beta/2-2d\quad(|u|\le\alpha),
 \qquad g(0),g(q)>2d.
```

取弧上为 $`-\beta/2`$、弧外为 $`\varepsilon/2`$ 的阶梯函数。由严格不等式，它在 $`q`$ 的 Poisson 平均为正，在 0 的平均更大。将两个值都略微下移，在弧外很窄的两段作连续过渡，两个平均仍严格为正。用实余弦多项式一致逼近这个连续偶函数，再把每个 $`\cos(ju)`$ 换成 $`z^j`$，即得所需的 $`g`$。以下参数只依赖这次选择及 $`q`$。

置 $`F=\exp(hg)`$。取 $`0<\rho<q`$ 使 $`|z|\le\rho`$ 时 $`\Re g(z)\ge d`$。选固定 $`\mu>0`$ 使 $`\mu\log(1/\rho)<d/4`$，令 $`m=\lceil\mu h\rceil`$。以 $`V`$ 表示 $`1/F`$ 的前 $`m`$ 项 Taylor 多项式。由 Cauchy 估计，其系数绝对值和满足

```math
 \|V\|_1\le m H^{-d}\rho^{1-m}\le H^{-d/2}.
```

取 $`L=\lceil C_0 h\rceil>m`$，令 $`S`$ 为 $`F`$ 的前 $`L`$ 项。半径 2 上 $`|F|\le H^{\max_{|z|=2}\Re g(z)}`$，所以取足 $`C_0`$ 可使闭单位盘内的截尾不超过 $`H^{-\beta-4d-1}`$。令

```math
 D(z)=S(z)-S(1)z^L,\qquad B_a(z)=D(z)(V(z)+az^m).
```

于是 $`D(1)=0`$，$`\max_{|z|\le1}|D-F|\ll H^{-\beta/2-2d}`$，且 $`D(q)\ge H^{2d}/2`$。倒数截断保证 $`B_a\equiv1\bmod z^m`$，即使调整 $`a`$ 也不改变这个条件。

取偶数 $`N=O(h)`$ 足够大，令 $`U_a(z)=B_a(z)+z^N B_a(1/z)`$。具体要求 $`N-L-m\ge m`$，且 $`q^{N-L-m}H^{\varepsilon/2}\le H^{-2}`$。把 $`B_a`$ 分成常数部分和关于 $`a`$ 的一次部分，由单位圆上的界，两部分的每个系数都是 $`O(H^{\varepsilon/2})`$。故在 $`q`$ 处，两部分的逆序贡献均为 $`O(H^{-2}/(1-q))`$，记作 $`e_0,e_1`$。取

```math
 a=\frac{\sqrt{G_v/A}-D(q)V(q)-e_0}{D(q)q^m+e_1}.
```

分母主项至少为 $`qH^{7d/4}/2`$，故可解。又 $`|V(q)|q^{-m}\ll H^{-d/4}`$，所以 $`a=o(1)`$ 一致成立。取 $`P=U_a^2`$，则

```math
 P(z)\equiv1\bmod z^m,\quad P(1)=P'(1)=0,\quad P(q)=G_v/A.
```

由 [189 第 3 节](189-positive-gap.md) 的移相恒等式，乘子是一个实数的平方。圆上 $`|P|\le4|B_a|^2`$，由 $`D`$ 的两种上界可得全圆 $`|P|\le H^\varepsilon`$、指定弧上 $`|P|\le H^{-\beta-d}`$。余量 $`d`$ 将用于删去近距项。

## 4. 为什么放大系数不破坏空窗

设 $`P(z)=\sum_{j=0}^{2N}p_j z^j`$。常数项为 1，$`0<j<m`$ 时 $`p_j=0`$，其余项均有 $`|p_j|\le H^\varepsilon`$。所以即使 $`q`$ 很接近 1，所有实际采用的正指标都满足 $`X_j=vq^j\le v/4`$，且仍有 $`X_j\ge v\exp(-O(h))`$。

按 $`\varepsilon,\mu,\ell`$ 选固定整数 $`D_0\ge12`$ 使 $`(D_0-1)\mu\ell>\varepsilon`$。在 [185 第 2 节](185-odd-window.md) 的核中把 40 换为 $`4D_0`$，可移线到虚部 $`\pm D_0`$。核中的平方因子因此按 $`e^{-2D_0|u|}`$ 衰减。仍取足正弦幂的常数，得 $`w(x)\ll h^{-8}x^{-D_0}`$ 对 $`x\ge 4/3`$ 成立。频率端的双指数估计只改固定常数，取足截高常数 $`C`$ 后，尾和可小于 $`H^{-10-\varepsilon}`$。核常数先于 $`A`$ 和插值系数确定。上面对 $`G_v/A`$ 仅需同一量级的上下界。

在 [189 式 (3)](189-positive-gap.md) 中按以下方式加权。

* $`j=0`$ 的窗误差仍是单份 $`O(h^{-7})`$。对 $`j\ge m`$，非对角配对至少一端达到 $`v/2`$。按 [188 第 3 节](188-three-phase.md) 分层，较大端在 $`[2^{i-1}v,2^iv]`$ 且至多 $`n^2`$ 时，归一化后的界为 $`O(h^{-7}2^{(2-D_0)i}q^{(D_0-1)j})`$。更大端由幂次衰减直接处理。加权总误差为 $`O(h^{-7}H^\varepsilon q^{(D_0-1)m})+o(1)=o(1)`$。原窗取 $`D_0=12`$ 时，这一计算只保证 $`11\mu\ell>\varepsilon`$ 的情形。
* 其余幂次误差乘 $`O(h H^\varepsilon)`$ 仍趋于零。截高误差先分出极点再估计。于是如 189 一样，常数和线性对角同时消失，主特征极点恰好给出 $`-G_v`$。
* 由每单位高度的零点数 $`O(H+\log(2+|t|))`$ 及 $`|W(1/2+\mathrm it)|\ll(1+|t|)^{-1}`$，每条特征上截高内的绝对和为 $`O(H\log(2+Ck))`$。故删去 $`|\gamma_r-\gamma_s|\le B`$ 的代价至多为 $`O(H^{2-\beta-d}\log^2(2+Ck))=o(1)`$。

这就得到 (4)。上确界只约束带插值条件且按 (1) 统一压低的单向尺度和。它不限制仅在离散零点差上小、或利用相位抵消的方案。即使乘子非负，$`\Re(z_r\overline{z_s})`$ 仍有两种符号。

[PoissonGap.lean](../lean/PoissonGap.lean) 的 8 条声明严格通过，覆盖幂级数截断的整除性、修正后平方的低阶系数、斜率与插值、调和测度不等式的代数整理、几何幂界和最终余量传递。环境同 [189](189-positive-gap.md)，仅用标准三公理。调和分析、窗与零点估计及 (4) 仍为纸面推导。
