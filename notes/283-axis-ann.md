# 283 · 平方周期上的对数截断与第一谐波

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisAnn.lean)

[282 式 (4)](282-axis-unit.md) 的每一项都有对数奇点。现在先把主项扣去，再截取一段和数。用 [137](137-short-grid.md) 的 Dirichlet GRH 输入，可以在同一条随机平方周期上用第一谐波替换对数核，误差在所需的绝对尺度趋零。这里允许增加周期长度。

## 1. 保留移位因子

记 $`H=\log n,h=\log H`$，$`B=2^L`$，$`L`$ 如 [280](280-axis-frob.md)，故 $`B\asymp\sqrt n`$。设 $`R(v)`$ 计所有有序素数对，权为两端对数之积，定义

```math
 E(v)=R(v)/v-\mathfrak S(v),\qquad
 F(t)=\sum_{|u|\le B} E(n+2u)e^{2\pi iut}.
```

这里 $`\mathfrak S`$ 是完整奇异级数。令

```math
 K(t)=\frac1L\sum_{j=0}^{L-1}\cos(2\pi 2^j t),
 \qquad Y(t)=(1-K(t))F(t)=\sum_d y_d e^{2\pi idt}.
```

用半差作指标，所以移位指数从 0 开始。系数为实数，支撑在 $`|d|\le 2B`$。由 [135 第 5 节](135-mod-square.md)，

```math
 y_0=E(n)-\frac1{2L}\sum_{j=1}^L(E(n+2^j)+E(n-2^j)),
 \qquad J(n)/n=\Delta(n)+y_0+o(1). \qquad (1)
```

只在常数项用这个归约，不在全部系数上累加去权误差。

## 2. 一圈上截断对数核

取 $`Q=2^s-1`$，相位 $`t=a/Q`$，定义 $`\langle f\rangle_t=s^{-1}\sum_{j=0}^{s-1}f(2^jt)`$。若 $`e^{2\pi it}`$ 的阶大于 $`2B`$，则 [282 式 (1)](282-axis-unit.md) 给出

```math
 \frac1{\log 2}\left\langle
 \sum_d y_d\log|1+e^{2\pi id\,\cdot}|
 \right\rangle_t=y_0.
```

把每个对数换成 $`P_T(x)=\sum_{r=1}^T(-1)^{r-1}\cos(2\pi r x)/r`$。这是对数的傅里叶部分和，也可先在单位圆内展开再取径向极限。以下是有限恒等式，无需在奇点附近逐项估尾

```math
 \boxed{\left\langle\sum_d y_d P_T(d\,\cdot)\right\rangle_t
 =\sum_{T/2< r\le T}\frac{\langle\Re Y(r\,\cdot)\rangle_t}{r}.} \qquad (2)
```

先全用正号，再扣除偶数项的两倍。两倍的偶数项经过一次平方，整圈均值等于前一半正号项，恰好抵消。右边若除以 $`\sum_{T/2< r\le T}1/r`$，其常数项在每个 $`T`$ 都精确为 $`y_0`$。

## 3. 长周期只取第一项

取 $`a`$ 在 $`0,\ldots,Q-1`$ 中均匀，$`2^{s/2}>8B`$。则

```math
 \boxed{\mathbb E_a|\langle Y\rangle_{a/Q}-y_0|^2
 \ll \frac{H^3\sqrt B}{s}.} \qquad (3)
```

对每个 $`j\ge0`$ 且 $`2^j\le 2B`$，先证

```math
 \sum_{d\ne0}|y_{2^j d}|^2\ll H^3\sqrt B\,2^{-j/2}.
```

将系数写成截短列与它的移位平均之差。每个移位在上式下都是一段公差 $`2^{j+1}`$ 的偶数列，删除零指标最多分两段，长度 $`O(B/2^j)`$。按 [137 式 (1)](137-short-grid.md) 分别估计，再对平均用 Jensen 即得。若 $`2^j>2B`$ 左边为零。

令 $`Y_*=Y-y_0`$。对 $`0\le j\le s/2`$，由网格正交性

```math
 \mathbb E_a Y_*(2^j a/Q)\overline{Y_*(a/Q)}
 =\sum_{d\ne0}y_d y_{2^j d}.
```

因为 $`2B(2^j+1)< Q`$，同余必为相等。由 Cauchy，绝对值至多 $`O(H^3\sqrt B\,2^{-j/4})`$。平方映射在网格上是置换，超过半圈的相关等于反向短距离相关的共轭。对两次求和按相对距离合并，每个距离出现 $`s`$ 次。上述几何级数可和，于是得到 (3)。

## 4. 还需要一个方向

例如取 $`s=\lceil H^3\sqrt B\, h^2\rceil`$。阶不超过 $`2B`$ 的相位至多 $`O(B^2)`$ 个，概率趋零。以概率趋于 1，式 (2) 取 $`T=1`$、按其常数项归一后，和第 2 节的归一化对数平均之差至多 $`h^{-1/2}`$。这里估计的是整圈带符号和，未声称单点对数被余弦逼近。

因此对任意固定 $`c,\eta>0`$，若逐大偶数都能独立证明

```math
 \boxed{\Pr_a\left\{\Delta(n)+
 \left\langle(1-K)\Re F\right\rangle_{a/Q}
 \ge -1/1152+\eta\right\}\ge c,} \qquad (4)
```

就能由 (3) 和 (1) 推出原题。每个频率的权 $`1-K`$ 非负，$`\Re F`$ 仍有两种符号。下一步检验能否保留短周期并在 (2) 中挑选少量频率，同时避免直接读取配对误差表。

[AxisAnn.lean](../lean/AxisAnn.lean) 严格核验 7 条有限声明，限标准三公理子集。包括区间相减、偶数项、整圈平移、指数拆分、相关界与几何级数、正余量传递。短等差段估计、傅里叶运算和总体归约为纸面证明。式 (4) 与原题未证。
