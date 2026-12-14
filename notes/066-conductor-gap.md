# 066 · 在导子之间选一个固定幂范围的辅助弧上限

2026-12-14 · [题面](../README.md) · [前一篇](065-unit-average.md) · [Lean](../lean/ConductorGap.lean)

[058](058-density-fourier.md) 的分母上限是 $`n^{o(1)}`$。这次把上限推到两个固定正幂之间，保留多条特征的复零点。先寻找不含重要导子的短区间，再对每对导子比较两个上界。这样可在同一组弧上用 [065](065-unit-average.md) 的完整系数，同时保持弧外的平方和有固定幂次节省。

用零点表表示大分母主弧贡献的背景见 [Pintz 的显式公式](https://arxiv.org/pdf/1804.05561#page=5) 及 [Bhowmik–Grimmelt 定理 6.3](https://arxiv.org/pdf/2607.27282#page=24)。以下沿用 058 的素数和与等半径辅助弧，直接说明截断、参数选择和误差。

## 1. 结论

固定 $`0<\epsilon\le1`$，取充分小的常数 $`\delta=\delta(\epsilon)>0`$。记

```math
 H=\log n,\qquad h=\log H,\qquad k=\log h,\qquad
 Y=n^\delta,\qquad T=Y^{40}.
```

这里 $`Y`$ 沿用本篇的新取值。对每个本原导子 $`d\le Y^2`$ 的特征 $`\chi`$，选一个高度 $`T_\chi\in[T,T+1]`$，选法见第 2 节。将所有满足

```math
 H(1-\Re\rho)\le14k,\qquad |\Im\rho|< T_\chi
 \qquad (1)
```

的非平凡零点按重数列出，连同各自的特征。总数 $`O_\epsilon(h^\epsilon)`$。可以选出一个 $`Y\le Q\le Y^2`$，使以下结论成立。

保留导子不超过 $`Q`$ 的表项，另加入导子 1 的极点 $`\rho=1`$。所得指标集为 $`\mathcal I`$，记

```math
 \begin{aligned}
 a_i&=-n^{\rho_i-1}\quad\text{对零点},\qquad
 a_i=1\quad\text{对极点},\\[3pt]
 I_\rho(v)&=\int_0^3 x^{\rho-1}e(vx)\,dx,\\[3pt]
 J_{ij}(t)&=\int_{-Q}^Q I_{\rho_i}(v)I_{\rho_j}(v)e(-tv)\,dv.
 \end{aligned}
```

令 $`S(\alpha)=\sum_{p\le3n}(\log p)e(p\alpha)`$，只对素数求和。$`\mathcal M`$ 是单位圆上分母不超过 $`Q`$ 的所有既约分数周围半径 $`Q/n`$ 的弧并。对**每个** $`n/2\le m\le3n`$ 的偶数，纸面上有

```math
 \begin{aligned}
 &\frac1n\int_{\mathcal M} S(\alpha)^2e(-m\alpha)\,d\alpha\\[3pt]
 &\quad=\sum_{i,j\in\mathcal I}a_i a_j\,
 \mathcal K_m(\chi_i,\chi_j) J_{ij}(m/n)
 +O_\epsilon(h^{-6}).
 \end{aligned}
 \qquad (2)
```

这里 $`\mathcal K_m`$ 已延伸至全部分母，$`J_{ij}`$ 仍按原辅助弧的频率长度截断。所有配对共同使用同一个 $`Q`$，选取不依赖 $`m`$。

## 2. 将 058 的参数改成小的固定幂

使用 [058 第 2 节](058-density-fourier.md) 引用的 [Gallagher 无对数损失的零点密度估计，作者稿式 (1.8)](https://lemkeoliver.github.io/papers/15-AutoLFZDE.pdf#page=4)，记其指数常数为 $`C_0`$。要求

```math
 0<\delta\le1/1000,\qquad 41C_0\delta\le\epsilon/14.
```

对所有导子 $`d\le Y^2`$ 和高度 $`|\Im\rho|\le T+1`$ 的零点合计，$`w_\rho=H(1-\Re\rho)\le u`$ 的个数为

```math
 \ll (T+1)^{C_0u/H}\le e^{\epsilon u/14},
 \qquad 0\le u\le H/2 .
```

取 $`u=14k`$ 即得表长。按单位长度分段，所有 $`\Re\rho\ge3/5`$ 的这些零点的 $`n^{\Re\rho-1}`$ 总和为 $`O(1)`$，其中 $`w_\rho>14k`$ 的总和为 $`O(h^{-7})`$。这里只用计数界，不需要唯一例外零点。

对各特征照 058 第 3 节另取实部 $`3/5\le c_\chi\le7/10`$ 和高度 $`T_\chi`$，避开轮廓附近零点。共轭特征可选相同的轮廓。新参数下，截断 Perron、两条横边和新竖边的总误差仍满足

```math
 (1+n/T)H^3+n^{7/10}TH^4\ll nY^{-30},
```

因为 $`70\delta<3/10`$。对 $`|v|\le Q`$ 分部求和并归一化后，每条特征的显式公式余项仍为 $`O(Y^{-25})`$。逐项核对如下。

- 分部求和及删去 $`p\le Q`$ 的代价为 $`O((1+Q)Y^{-30}+QH/n)`$。
- 小于 $`n^{9/10}`$ 的整数和素数高次幂绝对贡献为 $`O(n^{-1/10}H+n^{-1/2}H^2)`$。
- 将积分补到左端点 0 时，每条特征计入至多 $`O(TH)`$ 个零点，总代价 $`O(n^{-1/10}TH)`$。这里需要 $`65\delta<1/10`$。

用 057 的记号 $`F_\chi,\mathcal N`$，取 $`G_\chi=\sum_{i\in\mathcal I,\ \chi_i=\chi}a_i I_{\rho_i}`$。由 058 第 4 节的 Plancherel 估计，$`\|I_\rho\|_2\ll1`$ 对 $`\Re\rho>3/5`$ 的相关零点一致。因而

```math
 \mathcal N(G)\ll1,\qquad
 \mathcal N(F-G)\ll h^{-7}+Q^{5/2}Y^{-25}\ll h^{-7}.
```

[057 式 (4)、(5)](057-lifted-pairs.md) 的误差为 $`O(Q^4 H^2/n+h^{-6})`$。展开 $`G`$ 后即得 (2)，但暂时还要把每个 $`\mathcal K_m`$ 截到分母 $`Q`$。

## 3. 同时延伸所有配对

先按 (1) 收集全部导子的对数，包括极点的 0，记不同取值个数为 $`r`$。从 $`\log Y`$ 起向右排 $`r+1`$ 个左开右闭、长度 $`2h^2`$ 的相邻区间。因 $`2(r+1)h^2=o(\log Y)`$，这些区间都在 $`[\log Y,2\log Y]`$ 中。至少一个为空，取它的右端点为 $`\log Q`$。此时每个保留导子 $`d`$ 都满足

```math
 d\le Qe^{-2h^2}.
 \qquad (3)
```

设两端导子为 $`d,f`$，令 $`L=\mathrm{lcm}(d,f)`$。需要注意，(3) 不能直接推出 $`L\le Q`$。

- 若 $`L\le Qe^{-h^2}`$，用 065 式 (7) 或其中不计分子节省的版本，分母尾绝对和为 $`O(h e^{-h})`$。
- 若 $`L>Qe^{-h^2}`$，则 $`(d,f)/\sqrt{df}=\sqrt{df}/L\le e^{-h^2}`$。由 057 第 1 节延到无穷的绝对和，全部分母合计也只有 $`O(h e^{-h^2})`$。

两种情形都允许将截断和换成完整系数。这时 $`|J_{ij}|\ll1`$，且 $`\sum_i|a_i|\ll1`$ 已在第 2 节证明，全部配对的延伸误差至多 $`O(h e^{-h})`$。这就证明 (2)。

## 4. 弧外的平方和

对 $`n\le m\le2n`$，写 $`E_n^{(Q)}(m)`$ 为 059 的弧外归一化系数，采用本篇选定的 $`Q`$。被积函数仍为 $`(1-K_m)S^2`$，保留余弦平均的符号。由 [059 第 4 节](059-exterior.md)，因 $`H^{200}\le Q\le n^{1/8}`$，有

```math
 \sum_{\substack{n\le m\le2n\\2\mid m}}
 |E_n^{(Q)}(m)|^2\ll n^{1-\delta}H^6 .
```

所以绝对值超过 $`1/H`$ 的弧外系数所对应的偶数至多 $`O(n^{1-\delta}H^8)`$ 个。这里有固定幂次节省，但控制的是**扩大辅助弧后剩下的部分**。两组辅助弧之间的贡献已经移入 (2) 的复零点配对中，不能省去。

## 5. 核验范围

[ConductorGap.lean](../lean/ConductorGap.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ConductorGap.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ConductorGap.gap | 对任意实数有限集构造左开右闭的空区间 |
| BOC.ConductorGap.pair | 在对数坐标上证明两种配对估计总有一种足够小 |
| BOC.ConductorGap.total | 将统一的配对误差按权求和 |

密度定理、轮廓估计、弧内公式和弧外估计为纸面证明。下一步检验能否将 $`J_{ij}`$ 也换成完整卷积，并排除高虚部零点。冻结命题未证。
