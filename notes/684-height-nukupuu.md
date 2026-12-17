# 684 · 加整数基线后的同时比较，全部外幂在零尺度读出同一项

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightNukupuu.lean)

用 [683](683-height-akialoa.md) 中 $`B_r=o(1)`$ 的权，记 $`D=\lambda L/m`$，$`C`$ 为 [682](682-height-akikiki.md) 的移位矩阵。取

```math
 M=m^2,\quad \alpha=DM\sim H^2/2,\quad
 T=N(MI-G_p(C)/D),\qquad N=L^{4L}(L^k-1)^{4L}.
```

这里 $`G_p(C)`$ 指把 $`z`$ 换成 $`C`$。由 [680](680-height-anianiau.md) 的公分母及 683 的 $`P_s`$ 均为代数整数，$`T`$ 在圆分域上整。无需为权另乘 $`k`$。选择负号是为了把待证上界改成行列式下界。

记 $`\mathbb E_\sigma`$ 为全部嵌入平均，定义

```math
 \ell=\frac1k\mathbb E_\sigma\log|\det\sigma T|,\qquad
 \boxed{\alpha(\log(NM)-\ell)=Y_k^*+o(1).} \qquad (1)
```

## 1. 迹与普通大小

在每个嵌入，除去 $`NM`$ 后的矩阵是

```math
 (1-Y_k^*/\alpha)I-E_\sigma/\alpha,\qquad
 \mathrm{Tr}(E_\sigma)=0,\quad \|E_\sigma\|_{\rm op}\ll B_r.
```

因非零次移位的迹都为零。这是正规矩阵，特征值为 $`1-(Y_k^*+e_j)/\alpha`$，其中 $`\sum e_j=0`$。由 [681](681-height-iiwi.md) 的 $`Y_k^*=O(h)`$，它可逆。展开对数实部，得更精确的

```math
 \ell=\log(NM)+\log(1-Y_k^*/\alpha)+O(B_r^2/\alpha^2).
```

于是 (1) 的误差为 $`O((h^2+B_r^2)/\alpha)`$。取迹再取对数给同一主项，但行列式允许逐素看全部 Smith 指数。

对 $`1\le j\le k`$，记 $`q_j=\binom kj`$、$`T_j=\bigwedge^j T`$，则

```math
 0\le\frac{h_\infty(T_j)-\tfrac12\log q_j}{j}-\ell
 \ll B_r/\alpha. \qquad (2)
```

因为每个嵌入下 $`T_j`$ 的 $`q_j`$ 个奇异值是取 $`j`$ 项的乘积。它们的均方根至少是几何平均，至多是最大值。单项奇异值的对数极差为 $`O(B_r/\alpha)`$，而对数乘积的平均是原平均的 $`j`$ 倍。这同时控制所有外幂。

## 2. 有限处总损失

按 [OpenAI 12 月 14 日稿的同时比较与矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L205-L265)，两点距离取一，另记尺度为 $`s>0`$。对 $`T_j`$，设 $`v`$ 处 Smith 对角元负对数为 $`b_{vi}`$，以 $`|p|_v=p^{-1}`$ 归一。置

```math
 F_j(s)=\frac1{js}\sum_{v\ \mathrm{finite}} n_v
 \left(-\log\left(\frac1{q_j}\sum_{i=1}^{q_j}e^{-s b_{vi}}\right)\right).
```

仅有限处非零，$`n_v`$ 为局部次数除以全域次数。对每个固定矩阵先取极限。有

```math
 \boxed{F_j(s)\le\lim_{u\downarrow0}F_j(u)=\ell
 \le\frac{h_\infty(T_j)-\tfrac12\log q_j}{j}.} \qquad (3)
```

第一步由凸性。导数给每处 $`b_{vi}`$ 的平均。由行列式乘积公式和 $`\det T_j=(\det T)^{\binom{k-1}{j-1}}`$ 得中间等号。最后一步就是 (2)。同时比较的原上界是更宽的 $`h_\infty(T_j)/j`$。对 $`j=k`$ 所有尺度均取等。

因此共同分母的对数可以从两边一起扣掉。在零尺度，扣去已知的维数项、乘上 $`\alpha`$ 后，比较的两边只差 $`o(1)`$，都含有同一个 $`Y_k^*`$。这一直接比较仍缺独立输入。

## 3. 一个足够的有限处下界

由 (1)、680 与 [677](677-height-palila.md)，若能独立证明某个 $`j,s`$ 满足

```math
 \alpha(\log(NM)-F_j(s))-8\lambda du\le 1/4608, \qquad (4)
```

则原题成立，因从 $`1/2304`$ 到 $`1/1152`$ 尚有余量。这里 $`s`$ 可以依赖中心。下一步取只漏一位置的复权。此时仅剩常数和一个非零频率，直接算出哪些有限处、哪些前缀承担 (4)，检查正尺度能否保持精度。

Lean 核实对数误差、缩放、扰动和去均值平方。一般外幂、乘积公式和渐近为纸面。
