# 641 · 逐素数取绝对值后的均方，变长前缀仍有大筛节省

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightKnot.lean)

沿用 [575](575-height-auklet.md) 的参数和 [639](639-height-sabrewing.md) 的 $`F_p`$。所有函数在 $`[1,3X]`$ 外补零，取 $`W=P-R/V`$。写

```math
 L_w(v)=\sum_{p>Y}(\log p)|(F_p*w)(v)|,\quad
 \widehat w(\alpha)=\sum_y w(y)e^{2\pi i y\alpha}.
```

**纸面定理。** 对每个固定 $`A>0`$，

```math
 \boxed{\sum_{v\in\mathbb Z}L_W(v)^2\ll_A X^3 H^{-A}.} \qquad (1)
```

这里允许逐行取绝对值，再加总所有大素数。关键在于同一粗数表的不同前缀能一起估计。

## 1. 先保留辅助弧的宽度

设 $`2\le D\le z`$，在圆上对每个既约 $`a/q`$、$`q\le D`$ 取半宽 $`2D/(qX)`$，并集为 $`\mathcal A`$。不改变冻结主弧。若 $`\|w\|_\infty\ll H`$，则

```math
 \sum_v L_w(v)^2\ll H^8\left(X^3/D+X\sup_{\mathcal A}|\widehat w|^2\right). \qquad (2)
```

将 $`p`$ 按 $`N< p\le 2N`$ 分段，从 $`N=Y`$ 开始。非空段有 $`N\le3X/z`$。写 $`M=\lfloor3X/N\rfloor`$，则 $`NM\asymp X`$。每段用 Cauchy 和 Parseval，平方和至多常数乘

```math
 NH^2\int_0^1 |\widehat w|^2\sum_{p\ {\rm in\ segment}}|\widehat F_p|^2.
```

弧内直接用 $`\int\sum_p|\widehat F_p|^2\ll NM`$，且 $`N\ll X`$。弧外用分母上限 $`\lfloor X/D\rfloor`$ 的 Dirichlet 逼近，得 $`D< q\le X/D`$，误差至多 $`q^{-2}`$。相差 $`1\le j\le q/2`$ 的指标，其频率圆距至少 $`1/q-j/q^2\ge1/(2q)`$。分成长度至多 $`q/2`$ 的段后，每个长 $`1/M`$ 的格内点数至多

```math
 K\ll(1+N/q)(1+q/M),\qquad
 K/N\ll1/N+1/q+1/M+q/(NM)\ll1/D .
```

## 2. 如何保留截断

对次数不超过 $`M`$ 的三角多项式 $`T`$，每格内 $`|T|^2`$ 的上确界至多该格平均加总变差。求和并用 Parseval，

```math
 \sum_p |T(p\alpha)|^2\le K(M\|T\|_2^2+2\|T\|_2\|T'\|_2)
 \ll KM\|T\|_2^2.
```

因 $`p>z`$，$`\widehat F_p(\alpha)`$ 正是系数 $`R(t)[t>1]`$ 在 $`p\alpha`$ 的前 $`\lfloor3X/p\rfloor`$ 项。把序列补零到二次幂，前缀每层至多选一个二进区间。对所选各层作 Cauchy，再放大到每层全部区间和全部 $`p`$。每层诸多项式的平方范数之和至多 $`M`$，故

```math
 \sum_p|\widehat F_p(\alpha)|^2\ll H^2KM^2.
```

用 $`\int|\widehat w|^2\ll XH^2`$，段内弧外费用至多 $`O(X^3 H^6/D)`$。段数为 $`O(H)`$，跨段再用 Cauchy 即得 (2)。

## 3. 同一个单位类主项

取 $`D=H^{A+10}`$。对 $`q\le D`$，按 [490 第 1 节](490-height-kittiwake.md) 的素数余类估计，任何可能的例外导子最终都大于 $`D`$。对单位类和 $`u\le3X`$，素数对数权前缀为 $`u/\varphi(q)+O_E(XH^{-E})`$，任意固定 $`E`$ 均可，短于 $`\sqrt X`$ 时平凡估计。非单位类的总权至多 $`\log q`$。

同一单位类中计 $`R`$，只筛不整除 $`q`$ 的小素数。相邻奇偶层截在 $`C_E h`$ 附近，遗漏密度至多 $`(e O(h)/(C_E h))^{C_E h}`$，取常数够大可吸收任意预定对数幂。取整至多 $`z^{O_E(h)}=X^{o(1)}`$。由于 $`q`$ 的素因子都不超过 $`z`$，密度正是 $`V/\varphi(q)`$，非单位类没有粗数。除以 $`V`$、合并至多 $`D`$ 类并分部求和只损失固定对数幂。因此 $`\sup_{\mathcal A}|\widehat W|\ll_B XH^{-B}`$ 对任意固定 $`B`$ 成立，代入 (2) 完成证明。

**边界。** [640](640-height-peppershrike.md) 用的是 $`HU-R/V`$，直接换回只有逐中心 $`o(X)`$。下一步把对数权本身编入一次零一选择，保留 (1) 的精度。

Lean 核频率间距用到的不等式、逐行 Cauchy 和尺度恒等式。解析估计为纸面证明。
