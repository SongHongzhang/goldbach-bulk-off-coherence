# 320 · 从小素数幂上的剩余读出第一次偏移的方向

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightResidue.lean)

[319](319-height-lattice.md) 的整数解把带符号重数分在两个最大公因数中。这里保留 [316](316-height-row.md) 的单端素数表，只用一次对数导数，改在每个小素数幂处取剩余。要判断的方向可以在圆周上用固定误差检验。

## 1. 实端和大素数处

沿用 $`H=\log n,\ h=1+\log H`$，$`S`$ 是不超过 $`x=n/2-2\sqrt n`$ 的奇素数集合。记 $`V=\{n\pm2^j:1\le j\le L\},\ N=2L`$，$`c_n=N`$，$`c_v=-1`$ 对 $`v\in V`$。令 $`w`$ 遍历 $`\{n\}\cup V`$，$`\Delta f=N^{-1}\sum_w c_w f(w)`$。本篇用 $`R(w),M(w)`$ 表示 [001](001-multiples-of-six.md) 的全圆与主弧项，令 $`C=\Delta R/n,\ A=\Delta M/n`$。题面量满足 $`J(n)/n=C-A+o(1)`$。

对任意 $`0\le\lambda\le512`$，取

```math
 K=2\lambda H^2/N,\qquad
 b_q=\lfloor K(n-q)/n\rfloor,\qquad
 Y=\sum_w\sum_{q\in S}\frac{c_w b_q}{w-q}.
```

这就是将 316 的多项式各根重数换成 $`b_q`$ 后的对数导数差。分成 $`Y=Y_{\rm P}+Y_{\rm C}`$，按 $`w-q`$ 是素数或合数选择。以下界对全部参数一致，

```math
 Y=O(H/n),\qquad Y_{\rm P}=\lambda C+O(h^2/H).
 \qquad (1)
```

第一式来自 316 第 4 节的对称差。每对移位产生 $`O(4^j/n^3)`$，再用 $`\sum_j4^j\ll n,\ b_q\ll H,\ |S|\le n`$。第二式先用

```math
 \left|\frac{b_q}{w-q}-\frac Kn\right|
 \le\frac{1+K|w-n|/n}{w-q}\ll 1/n .
```

由 [003 第 2 节](003-energy.md) 和 316 第 3 节，固定和数在小端集合中有 $`O(nh/H^2)`$ 个素数配对。按 $`|c_w|`$ 求和，取整误差合计 $`O(h/H)`$。以 $`r_w`$ 表示这些配对数，由相同的端点截取和去权，

```math
 R(w)=2H^2r_w+O(nh^2/H).
```

从而 $`(K/n)\sum_w c_w r_w=\lambda C+O(h^2/H)`$。这里 $`K`$ 中的 2 来自有序计数。证明了 (1)。

## 2. 只输入小素数幂

令 $`z=(n+\sqrt n)/3`$。由于 $`w-q`$ 为奇数，其每个真素因子都不超过 $`z`$。令

```math
 m_\ell=\ell^{\lfloor\log_\ell(2n)\rfloor},\qquad
 B_0=\prod_{3\le\ell\le z,\ \ell\ \mathrm{prime}}m_\ell .
```

于是 $`B_0Y_{\rm C}`$ 为整数。可以不列出大端素数，直接求出这个整数模 $`B_0`$ 的剩余。对每个 $`\ell`$，只取 $`q\equiv w\bmod\ell`$ 的项，写 $`w-q=\ell^a u`$，其中 $`\ell\nmid u`$。置

```math
 r_\ell\equiv\sum_{\substack{w\in\{n\}\cup V,\ q\in S\\ \ell\mid w-q}}
            c_w b_q\frac{B_0}{\ell^a}\,u^{-1}
            \pmod{m_\ell}.
```

此处第一项指标 $`w`$ 仍遍历和数，$`u^{-1}`$ 是模逆。每个入选分母都大于 $`n/2>\ell`$，故必为合数。未入选的合数分母在此处为单位，乘上 $`B_0`$ 后对剩余无贡献。于是 $`r_\ell\equiv B_0Y_{\rm C}\pmod{m_\ell}`$。中国剩余定理给出

```math
 \theta_\lambda=
 -\sum_\ell\frac{r_\ell\, (B_0/m_\ell)^{-1}_{\bmod m_\ell}}{m_\ell}
 +\lambda(1/2304-A)\pmod1 .
```

首项恰为 $`-Y_{\rm C}\bmod1`$。由 (1)，写 $`\|\cdot\|_{\mathbb R/\mathbb Z}`$ 为到最近整数的距离，则

```math
 \boxed{\left\|\theta_\lambda-\lambda Z\right\|_{\mathbb R/\mathbb Z}
      =o(1),\qquad Z=J(n)/n+1/2304.} \qquad (2)
```

其中 $`A`$ 也可用 [307 式 (2)](307-bit-mask.md) 的整组分母和取中心减移位平均代替，误差仍为 $`o(1)`$。这里还用了 307 第 3 节的主弧估计。以下只需要固定的绝对精度。

## 3. 加倍时只看第一次离开小区间

令 $`j_0=\lceil 3\log_2 h\rceil`$。从 $`j=j_0`$ 开始，逐次减 1 到 0，取 $`\lambda=512\cdot2^{-j}`$。每次任选 $`a_j\in[-1/2,1/2]`$，满足

```math
 \|a_j-\theta_\lambda\|_{\mathbb R/\mathbb Z}\le 1/64 .
```

考察下列条件。

> 第一次出现 $`|a_j|\ge1/8`$ 时，$`a_j`$ 为正。若直到最后也没有出现，条件同样成立。

对每个充分大偶数，只要有一组允许的读数满足条件，就能推出题面下界。

事实上，由 003 的上筛及 [004](004-truncation.md) 的主弧估计，有 $`|Z|\ll h^2`$。首个尺度上 $`|\lambda Z|\le1/4`$ 对充分大 $`n`$ 成立。由 (2)，圆周误差至多 $`1/32`$。只要 $`|\lambda Z|\le5/16`$，由 $`|a_j|\le1/2`$，两数之差的绝对值至多 $`13/16`$。所以最近的整数只能是零，实误差也至多 $`1/32`$。

若 $`|a_j|<1/8`$，则 $`|2\lambda Z|\le5/16`$，可以继续。第一次离开时若 $`a_j>0`$，就有 $`\lambda Z\ge3/32`$。若始终没有离开，最后有 $`512Z\ge-5/32`$。两种情形都给出 $`J(n)/n>-1/1152`$。全过程只用 $`O(1+\log h)`$ 个尺度。没有要求大正值在后来绕圈时仍保持正号。

## 4. 算术张量比较还缺哪一步

第二节的有限处信息带有剩余类。把这些相位相乘得到单位根，再乘上已知的主弧修正相位。若希望始终使用代数数，可把修正角舍入到最近的 $`1/256`$ 倍数，仍在允许的读数误差以内。

单独把每个单位根当作标量取局部张量值会抹掉这部分信息，因为任一有限处的绝对值都是 1。即使改用 $`1-\zeta`$，反向的 $`1-\zeta^{-1}=-\zeta^{-1}(1-\zeta)`$ 也有相同绝对值。这个限制不适用于另有固定参照项的矩阵。下一步要检验能否用同一组整数系数和一个固定参照相位，在指定嵌入下控制第一次离开的方向。

[HeightResidue.lean](../lean/HeightResidue.lean) 严格核验十条有限声明，限标准三公理子集，涉及分母同余、剩余合并、取整、圆周提升、加倍和终点常数。上筛应用、局部公式及整体推论为纸面证明。第 3 节条件尚未证明，原题未证。
