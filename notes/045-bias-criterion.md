# 045 · 负修正的充分条件与移位误差

2026-12-14 · [题面](../README.md) · [前一篇](044-prime-tail.md) · [Lean](../lean/BiasCriterion.lean)

[039](039-arc-residue.md) 把中心修正从四变量积分中分离出来，[043](043-moving-prime.md) 给出了关于导子最小奇素因子的必要条件。本篇将 [044](044-prime-tail.md) 的上限用于反方向。**仍有两个未证前提**，一个控制剩余积分，一个限制负修正。以下解析推导均为纸面结果。

## 1. 两个前提与结论

设 $`n`$ 为充分大的偶数，写

```math
 H=\log n,\quad h=\log H,\quad k=\log h,\quad t=\log k,
 \qquad G_c(h)=\frac{2h}{k}(t-c).
```

沿用 039 中的 $`K_n`$、$`Z_n^\circ`$ 和 [032](032-four-factors.md) 中的 $`s_j,a,b`$。令

```math
 \rho_n=\max(0,-K_n/\mathfrak S(n)).
```

没有小导子表项时 $`\rho_n=0`$。设以下两项对全部充分大的偶数成立。

1. 039 式 (2) 的剩余积分估计成立，即

```math
 \max_j\sup_{a+b<1} e^{(1-a-b)s_j}
 |Z_n^\circ(s_j;a,b)|\ll h^4 .
 \qquad (1)
```

2. 有一个固定 $`c<1`$ 使

```math
 \rho_n\le\frac1{1152e^\gamma G_c(h)}.
 \qquad (2)
```

则原题实部满足

```math
 \frac{J(n)}n\ge-\frac1{1152}
 +\frac{1-c}{4608\,t}
 \qquad (3)
```

对所有充分大的偶数成立。特别地，有假设 (1)、(2) 时就能推出冻结命题。证明要保留 $`1/t`$ 级的余量，只写 $`o(1)`$ 不够。

## 2. 量化移位平均

令 $`A`$ 表示对 $`m=n\pm2^j`$ 的等权平均，每个符号和 $`1\le j\le L_n`$ 各取一次。设 $`W(m)=m/\varphi(m)`$，$`w(d)=\mu(d)^2/\varphi(d)`$。有两个一致界

```math
 A(W(m)^2)\ll1,\qquad
 A\left(\sum_{d\mid m}w(d)(1+\log d)\right)\ll1 .
 \qquad (4)
```

为同时证明两式，令 $`b=1,2`$，对平方自由数用乘法权

```math
 f_b(p)=(1-1/p)^{-b}-1,\qquad
 W(m)^b=\sum_{d\mid m} f_b(d),
```

并在非平方自由数上令权为零。$`f_1=w`$。下文对两种权都允许乘上 $`1+\log d`$。偶数因子 2 只改变常数，因为 $`m`$ 为偶数且权只计平方自由数。

对奇数 $`d`$ 写 $`r_d`$ 为 2 模 $`d`$ 的乘法阶，$`r_1=1`$。若 $`r_d\le R`$，则 $`d\mid V_R=\prod_{j\le R}(2^j-1)`$。由 $`\log V_R\ll R^2`$ 和 [Mertens 估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，对 $`R\ge2`$ 有

```math
 \sum_{r_d\le R} f_b(d)(1+\log d)
 \le W(V_R)^b
 \left(1+\sum_{p\mid V_R}\frac{f_b(p)}{1+f_b(p)}\log p\right)
 \ll (\log(2R))^{b+1}.
```

将素数在 $`R^2`$ 处分开，较大的部分用 $`f_b(p)\ll1/p`$ 和对数和界即可。这是 [001 第 4 节](001-multiples-of-six.md) 按阶求和的方法。对阶分成倍增区间，就有 $`\sum_{d\ {\rm odd}} f_b(d)(1+\log d)/r_d<\infty`$。

取 $`Z=\exp(H^{1/4})`$。对 $`d\le Z`$ 用整除频率上界 $`1/r_d+1/L_n`$，第二项的总贡献至多

```math
 \frac{1+\log Z}{L_n}
 \prod_{p\le Z}(1-1/p)^{-b}
 \ll H^{-1/4}.
```

对 $`d>Z`$ 逐个 $`m`$ 用

```math
 \sum_{d\mid m}f_b(d)(1+\log d)^2\ll h^{b+2}.
```

确实，按 $`W(m)^b`$ 归一化后，$`\log d`$ 是独立选取的 $`\log p`$ 之和，概率为 $`1-(1-1/p)^b\le b/p`$。对 $`j=1,2`$ 有 $`\sum_{p\mid m}(\log p)^j/p\ll h^j`$。小于等于 $`H`$ 时用 Mertens，大于 $`H`$ 时用 $`(\log p)^{j-1}/p`$ 递减以及 $`\sum_{p\mid m}\log p\ll H`$。故均值为 $`O(h)`$，方差为 $`O(h^2)`$，又 $`W(m)\ll h`$。于是大于 $`Z`$ 的部分总共 $`O(h^{b+2}/\log Z)`$，得到 (4)。

## 3. 恢复主弧和被删移位

令 $`M_n(m)`$ 是以中心 $`n`$ 的弧和素数范围在频率 $`m`$ 上的主弧项。由 001 第 2 节的误差与 [004 第 2 节](004-truncation.md) 的绝对估计，写 $`Q=\lfloor\log_2(n+2)\rfloor^2`$，有

```math
 \left|M_n(m)/n-\mathfrak S(m)\right|
 \ll H^{-1}+\sum_{d\mid m}w(d)\min(1,\sqrt{d/Q}).
```

右边最小值乘以 $`\log Q`$ 后至多 $`2+\log d`$，因为 $`x e^{-x/2}\le2`$ 对 $`x\ge0`$ 成立。取平均由 (4) 得到 $`O(1/h)`$。只在移位上使用此结论，中心仍保留 $`M(n)=M_n(n)`$。

令 $`D_m=R(m)/m-\mathfrak S(m)`$，$`R`$ 为全部对数权有序素数对计数。由 [030 式 (1)、(4)](030-exponential.md) 在单位圆用 Cauchy 估计，有 $`|D_m|\ll\mathfrak S(m)\le W(m)`$，故 $`A(|D_m|^2)\ll1`$。由 [038 第 4 节](038-arc-exception.md)，为应用插值删掉的移位比例是 $`o(1/h)`$。现在用 Cauchy–Schwarz 恢复这些项，含 $`m/n`$ 的代价为 $`o(h^{-1/2})`$。

在 (1) 假设下，039 第 5 节在恢复前给出的误差为 $`O(1/h)`$。由以上两步，连同 [007 的截断估计](007-clip.md)、补齐素数端点的 $`O(H^2/\sqrt n)`$ 和将移位主项中 $`n`$ 换成 $`m`$ 的 $`O(h/\sqrt n)`$，得到

```math
 J(n)/n=\Delta(n)+K_n+O(h^{-1/2}),\qquad
 \Delta(n)=\mathfrak S(n)-M(n)/n .
 \qquad (5)
```

## 4. 两个范围各用一次截尾估计

取 $`c'=(1+c)/2`$，分界设在 $`T=e^\gamma G_{c'}(h)`$。若 $`W(n)>T`$，由 044 式 (2) 取指数 2，最终有 $`\Delta(n)\ge k^2`$。而 $`\mathfrak S(n)\le W(n)\ll h`$，由 (2) 得 $`K_n\ge-O(k/t)`$，故 (5) 已经给出正下界。

若 $`W(n)\le T`$，改用 004 第 3 节中的 $`E\log Q\ll1+W(n)`$。由 001 的显式误差及 004 的分解，

```math
 \Delta(n)=B_n^* U+O(t/k),\qquad
 U=\sum_{d\mid n,\ d>Q}w(d),\qquad
 B_n^*=\prod_{p\nmid n}\left(1-\frac1{(p-1)^2}\right).
 \qquad (6)
```

特别地 $`\Delta(n)\ge-O(t/k)`$。这也无条件地量化了 004 中心主弧的一致单侧界，因为第一种情形下 $`\Delta(n)`$ 本身为正。由 (2)，

```math
 K_n\ge-\frac{t-c'}{1152(t-c)}
 =-\frac1{1152}+\frac{1-c}{2304(t-c)}.
```

因 $`t/k+h^{-1/2}=o(1/t)`$，代入 (5) 即得 (3)。

## 5. 哪些实零点还需要处理

把 (2) 的分母写成算术条件。若小导子表项为 $`\xi`$，实零点为 $`\beta`$，导子为 $`d`$，则 $`\lambda=(1-\beta)H`$。令 $`b_d=d/(d,n)`$。只在 $`\xi(-1)\mu(b_d)=-1`$ 时需要

```math
 e^{2\lambda}\prod_{\ell\mid b_d,\ \ell>2}(\ell-2)
 \ \ge\ 1152e^\gamma G_c(h).
 \qquad (7)
```

下列是一组更强的充分条件，列出它以便和 043 的必要条件比较。对一切充分大的本原实特征导子 $`d`$，只考虑满足 $`(1-\beta)\log d\le1/30`$ 的实零点。

- 奇实特征或偶数导子的实特征没有这样的零点。
- 其余情形，设 $`p`$ 为导子的最小素因子，$`B=\log(1/(1-\beta))`$。存在固定 $`c_*<1`$ 使每个这样的零点都满足

```math
 p-2\ge1152e^\gamma G_{c_*}(B).
 \qquad (8)
```

在 039 的表内取足够小的固定 $`c_0`$，保证 $`4\cdot10^6 c_0\le1/30`$，并对这个选择使用 (1)。若有小导子表项，则 $`\lambda\le4\cdot10^6 h`$ 且 $`\log d\le c_0 H/h`$，恰在上述范围。第一条使它只能是奇数导子的偶实特征。负号要求 $`b_d>1`$，故 (7) 左端至少为 $`p-2`$。又因

```math
 B=h-\log\lambda\ge h-\log h-\log(4\cdot10^6),
```

对任意固定 $`c_*< c<1`$，最终都有 $`G_{c_*}(B)\ge G_c(h)`$。这是因为 $`G_{c_*}`$ 最终递增，把自变量从 $`h`$ 减少 $`O(\log h)`$ 只损失 $`O(t)`$，而两函数在 $`h`$ 处相差 $`2h(c-c_*)/k`$。这证明了 (7)。

第一条本身由冻结命题推出，见 [020](020-odd-bias.md) 和 [040](040-even-bias.md)。用作充分条件时仍须独立证明。043 在其导子假设下给出的必要条件与 (8) 的前两项相接，尚有严格余量和导子适用范围的差别。(7) 还利用了和数及零点的具体位置，有时比 (8) 弱得多。

## 6. 核验范围

[BiasCriterion.lean](../lean/BiasCriterion.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/BiasCriterion.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.BiasCriterion.logMoment | 一个对数矩足以控制边界和尾项 |
| BOC.BiasCriterion.omitShifts | 用全族二阶矩估计删去的子集 |
| BOC.BiasCriterion.criterion | 以第 4 节两种界为假设，合成带正余量的最终不等式 |
| BOC.BiasCriterion.margin | 两个截断常数给出的余量恒等式 |

还没有证明 (1) 或 (2)，也没有将上述解析归约全部形式化。下一步继续保留导子的强制素因子，检验能否把 (7) 中较难的情形缩小到可明确列出的和数族。
