# 061 · 放宽导子上限后的实零点区间

2026-12-14 · [题面](../README.md) · [前一篇](060-progression-tail.md) · [Lean](../lean/WideWindow.lean)

[053](053-window-gap.md) 给出了实零点的两个排除区间。现在用 [058](058-density-fourier.md) 和 [060](060-progression-tail.md) 扩大可用的导子范围。充分方向只需对 [059](059-exterior.md) 的一个弧外系数作单侧估计。构造偶数时有一个新的取整问题，下面用 3 或 5 解决。

## 1. 排除区间和两个方向

写 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$，固定 060 中足够小的正有理常数 $`\eta`$。给定实本原非主特征的导子 $`d`$ 和奇偶性 $`s=\xi(-1)`$，仍按 [051](051-zero-window.md) 第 2–3 节及 053 式 (1) 计算 $`\sigma_+(d,s)`$ 和 $`\sigma_-(d,s)`$，只更改候选偶数位长的**下限**。

具体地，对充分大的 $`d`$，取大于 $`e^e`$ 的解

```math
 \frac{\eta H_d}{\log\log H_d}=\log d,\qquad
 (L_d-3)\log2< H_d< L_d\log2 .
 \qquad (1)
```

沿用 051 的有理区间算法，在严格递增的区间上找整数 $`L_d`$。例如只试 $`L_d\ge30`$。对 [048 第 1 节](048-canonical-support.md) 规定的每个 $`m=m_0r^j`$，要求

```math
 l=\lfloor\log_2 m\rfloor\ge L_d,\qquad
 l^{100}\le d,\qquad u=\lfloor\log_2 l\rfloor\ge2.
```

固定 $`C=1/1152`$ 和正整数 $`M`$，门槛为

```math
 c_+(u)=C+\frac{M}{\lceil\sqrt u\rceil},\qquad
 c_-(u)=\max\left(C/2,C-\frac{M}{\lceil\sqrt u\rceil}\right).
```

在两档门槛下分别取通过 051 式 (6) 的 $`t/(2lu^3)`$ 与 0 的最大值。规定的区间为 $`(1-\sigma_\pm(d,s),1)`$，所用计算均有限，不需要输入零点。

**纸面结论。** 对每个充分大的固定 $`M`$，有如下两条蕴含。

- 若冻结命题成立，对所有充分大的导子，较窄的区间 $`(1-\sigma_+,1)`$ 都无相应特征的实零点。
- 假设存在常数 $`B>0`$，对所有充分大的偶数有

```math
 E_n(n)\ge -B/\sqrt h.
 \qquad (2)
```

若较宽的区间 $`(1-\sigma_-,1)`$ 对所有充分大的导子都无相应特征的实零点，则冻结命题成立。这里 $`M`$ 的下限可以依赖 $`B`$。

两个区间的宽度均为 $`O(1/\log d)`$。写 $`h_d=\log\log d`$、$`k_d=\log h_d`$，则

```math
 0\le\sigma_-(d,s)-\sigma_+(d,s)
 \ll_M\frac1{\log d\,\sqrt{h_d}\,k_d}.
 \qquad (3)
```

这是宽度差的绝对上界。某些导子的区间仍可能为空。

## 2. 每个候选自动满足新的导子限制

令 $`H_m=\log m`$、$`h_m=\log H_m`$、$`k_m=\log h_m`$。由 (1) 有 $`d\le\exp(\eta H_m/k_m)`$。对这个候选，取 $`A`$ 为其素因子集，$`Q_m=\lfloor\log_2(m+2)\rfloor^2`$，$`\omega`$ 为 [051](051-zero-window.md) 第 3 节的正系数。用 [046](046-cutoff-shift.md) 的独立抽取模型，写

```math
 F_m(z)=S_A\left(\omega e^{-2zH_m}
 -\Pr(V_A>Q_m e^{-\kappa_A})\right).
```

设实零点 $`\beta=1-z`$ 满足 $`F_m(z)\ge C/2`$。由 $`\omega\le1`$、$`S_A\ll h_m`$ 得

```math
 zH_m\le \tfrac12 k_m+O(1).
```

因此 058 在基点 $`m`$ 必定保留这个实零点，因其阈值为 $`14 k_m`$，且 Page 定理保证唯一。无需再从某个素数区间反推特征是否入表。由 046 式 (3) 和 $`\theta_d(m)=-\omega`$，有

```math
 -P_m(m)=F_m(z)+O(h_m^{-1/2}).
 \qquad (4)
```

若实零点命中较窄区间，存在通过有理检验的网格点严格大于 $`z`$。由 051 式 (7) 以及 $`F_m`$ 非增，

```math
 F_m(z)\ge C+\frac M{\lceil\sqrt u\rceil}-O(h_m^{-1/2}).
```

因此 (4) 适用。冻结命题成立时，060 式 (3) 要求 $`-P_m(m)\le C+O(k_m/h_m)`$。因为 $`u\sim h_m/\log2`$，取足够大的固定 $`M`$ 即矛盾。这就证明必要方向。

## 3. 把过大的负修正还原成候选

设某个充分大的偶数 $`n`$ 满足 $`-P_n(n)\ge C/2`$。由 046 必有保留的实零点，且 $`\theta_d(n)<0`$。记 $`z=1-\beta`$，$`b=d/(d,n)`$。同样有 $`zH\le k/2+O(1)`$，且 $`\log b=O(k)`$，后者由 $`|\theta_d(n)|\ll b^{-1/2}`$ 得到。

在原来的 $`Q_n,H`$ 下，先依次使用 [052 第 5 节及式 (1)](052-smooth-swap.md) 的两次比较。先将缺失部分换成 048 表中的 $`b_0`$，再将任选素数换成一个初段。这两个比较只用固定的正下界、局部因子和除数权。具体地，令

```math
 m_0=\mathrm{lcm}(2,d/b_0)
 \prod_{\substack{p\le y\\p\nmid2d}}p,\qquad A_0=\{p:p\mid m_0\}.
```

则对某个 $`y\ge1`$ 有 $`\log m_0\le H+O(k)`$，且

```math
 S_{A_0}\left(\omega e^{-2zH}-
 \Pr(V_{A_0}>Q_n e^{-\kappa_{A_0}})\right)
 \ge -P_n(n)-O(h^{-1/2}).
 \qquad (5)
```

这里 $`\omega`$ 已按 $`b_0`$ 重新计算。对数上限来自补回的因子至多为 $`b`$ 与有界的二次幂调整，初段交换不会增加乘积。到 (5) 为止未使用 048 最后关于补足位长的估计。

### 当补足用的素数太大时

若 $`b_0`$ 为奇数，取 $`r=2`$。若 $`b_0`$ 为偶数，需取 $`m_0`$ 的最小奇素因子 $`r`$，使 2 的指数保持不变。以前按 $`\log r\le\log d`$ 估计，在新的导子范围只给 $`O(H/k)`$，精度不够。

只要 $`r\le H`$ 就沿用它。否则 $`b_0`$ 只能为 2 或 6，且所有奇素因子都大于 $`H`$。此时有

```math
 \sum_{\substack{p\mid m_0\\p>2}}\frac1p
 \le\frac1{H\log H}\sum_{p\mid m_0}\log p\le\frac2h .
```

- 若 $`b_0=2`$，则 $`3\nmid d`$，把 3 加入初段。
- 若 $`b_0=6`$，则 $`3\mid d`$ 且 $`5\nmid d`$，把 5 加入初段。

加入的恰是第一个允许的任选素数，原初段为空。新的奇异级数不减且仍为 $`O(1)`$。若全部大于 $`H`$ 的素数都未抽到，新的随机乘积最多为 10，小于新的平移截点。因此新尾概率至多为 $`2/h`$，由并集界即得。(5) 的损失至多再加 $`O(1/h)`$。用更新后的 $`m_0`$，现在总有 $`r\le H`$。

### 一次补到两个下限

取最小的 $`j\ge0`$ 使 $`m=m_0r^j\ge\max(n,2^{L_d})`$。由于 $`d\le\exp(\eta H/k)`$，有 $`H\ge H_d`$。由 (1) 和 $`r\le H`$ 得

```math
 H\le H_m\le H+O(h).
```

取幂不改变素因子集，且 $`d/(d,m)=b_0`$。$`Q_m\ge Q_n`$，指数项损失为 $`O(h^2 k/H)`$，由 $`S_{A_0}\ll h`$、$`z\ll k/H`$ 即得。因此

```math
 F_m(z)\ge-P_n(n)-O(h^{-1/2}).
 \qquad (6)
```

由 058 第 5 节的 Siegel 定理推论，$`d`$ 最终超过 $`H`$ 的任意固定次幂，所以 $`l^{100}\le d`$。这就满足全部候选条件。

## 4. 充分方向与宽度差

若 (2) 成立却仍有任意大的违例，由 059 式 (1) 得 $`-P_n(n)\ge C-O_B(h^{-1/2})`$。对这些整数用 (6)，再按 051 第 4 节选严格大于 $`z`$ 的下一个网格点，移动损失为 $`O(h_m^{-2})`$。有理检验的误差为 $`O(h_m^{-1/2})`$。故对足够大的固定 $`M`$，该网格点通过较低门槛 $`c_-(u)`$，从而 $`0< z<\sigma_-(d,s)`$。导子趋于无穷，证明充分方向。

最后，对于单个候选，053 第 4 节的比较给出宽度差 $`O_M(1/(H_m\sqrt{h_m}))`$。任何通过检验的网格点 $`\tau`$ 都满足 $`\tau H_m\le k_m/2+O(1)`$，因为 051 式 (7) 和非负尾概率保证 $`S_A e^{-2\tau H_m}\ge C/3`$。由 (1)，

```math
 H_m\ge H_d\sim \eta^{-1}(\log d)k_d,\qquad
 k_m/H_m\le\eta/\log d .
```

对两档以同一候选集取最大值得到 (3) 和宽度上界。新计算允许所有达到旧位长下限的大导子候选，对每个固定的旧常数 $`c_0>0`$ 都如此，因为 $`h/k\to\infty`$。

## 5. 核验范围

[WideWindow.lean](../lean/WideWindow.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/WideWindow.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.WideWindow.free | 在两种偶缺失因子下判定 3 或 5 不整除导子 |
| BOC.WideWindow.large | 用素数对数总量控制大素因子倒数和 |
| BOC.WideWindow.insertSmall | 奇异级数不减且新尾概率很小时的损失比较 |
| BOC.WideWindow.scale | 把候选尺度下的宽度差换到导子尺度 |

候选变换、零点应用和两个蕴含为纸面结论。尚未证明 (2)，也未证明所需的区间无零点。冻结命题未证。
