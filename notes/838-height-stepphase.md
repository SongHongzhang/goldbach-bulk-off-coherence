# 838 · 保留指定中心的相位后，秩差替换的例外集变小

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepPhase.lean)

[837](837-height-stepmass.md) 在更大范围的有理弧上展开了两种权。本篇在每个给定的和数上先合并分子，再估计特征对。没有对整个混合乘积差取绝对值。

## 1. 回到有向读数

用 [833](833-height-stepcross.md) 的有序两点阵，$`X\le n< 2X`$ 为偶数，$`H=\log(4X), h=\log H,k=\log h`$。每张阵仍取同点整限制，二进尺度 $`\log_2 m`$，或按该文改用实高度。$`U_{d,b}`$ 扣的是实际主弧。记

```math
 B(\xi)=\widehat E_d(\xi)\widehat E_b(\xi)-\kappa_d\kappa_b\widehat P(\xi)^2,\quad
 B_{\mathcal D}(v)=\int_{\mathcal D}B(\xi)e(-v\xi)\,d\xi.
```

给定任意固定 $`N>0`$。取充分小的 $`c_N>0`$，$`R=\lfloor\exp(c_N H/k)\rfloor`$。用 837 的 $`\mathcal U_R`$，对 $`X/2\le v\le3X`$ 的每个整数和全部 $`d,b\in[0,H/8]`$ 一致有

```math
 \boxed{|B_{\mathcal U_R}(v)|\ll_N X h^{-N}.} \qquad (1)
```

因此写 $`\Delta C=C(n)-\mathbb A_s C(n+s)`$，有

```math
 U_{d,b}-J(n)/n=\frac{\Delta B_{\mathcal U_R^c}}{n(1+\kappa_d\kappa_b)}+O_N(h^{-N}) .\qquad (2)
```

而且除至多 $`O_N(XR^{-4/5})`$ 个偶数外，全部宽度**同时**满足

```math
 \boxed{|U_{d,b}-J(n)/n|\ll_N h^{-N}.} \qquad (3)
```

相较 833，这以较慢的误差衰减换取更少的例外。任一包含偶数的模 $`l\le R^{1/2}`$ 余类中，例外比例为 $`O_N(R^{-3/10})`$。两种误差结论可按需要分别使用。

## 2. 分子和的两种界

以下对 837 第 2 节整个 $`R`$ 范围成立。给定本原特征 $`\chi,\psi`$，导子 $`f,g`$，记 $`L=[f,g]`$ 为最小公倍数，$`d_v=L/(L,v)`$。若 $`q`$ 不是两导子的公倍数，下面的项取零。其余用相应的诱导特征记 Gauss 和，定义

```math
 T_q(v)=\frac1{\varphi(q)^2}\sum_{a\bmod q}^*
 G_{\bar\chi,q}(a)G_{\bar\psi,q}(a)e(-va/q).
```

对正整数 $`v`$ 有

```math
 \boxed{\sum_{q\le R}|T_q(v)|\ll
 \frac v{\varphi(v)}\frac{\sqrt{fg}}{L}\,d_v^{-1/3}.} \qquad (4)
```

两 Gauss 和非零要求 $`q=Lj`$，$`(j,L)=1`$ 且 $`j`$ 平方自由，另有对 $`L/f,L/g`$ 的限制可舍去。各和模长分别为 $`\sqrt f,\sqrt g`$，对分子只留 $`\chi(a)\psi(a)`$。由中国剩余定理，模 $`j`$ 上给 Ramanujan 和 $`c_j(v)`$，模 $`L`$ 上给特征 $`\chi\psi`$ 在频率 $`-v\bar j`$ 的和。

后一和至多 $`\sqrt{L(L,v)}`$。事实上在 $`p^a\Vert L`$，若乘积特征的局部导子为 $`p^r,r>0`$，则分组后须 $`v_p(v)=a-r`$，模长为 $`p^{a-r}p^{r/2}`$。若 $`r=0`$，用 $`c_{p^a}(v)`$ 的公式同样成立。于是总和至多

```math
 \frac{\sqrt{fg}}L\, d_v^{-1/2}
 \left(\frac L{\varphi(L)}\right)^2
 \prod_{p\nmid L}\left(1+\frac{|c_p(v)|}{(p-1)^2}\right).
```

对 $`p\mid L,\ p\mid v`$，这里的平方看似多损失一个 Euler 因子。此时局部和还可用平凡界 $`\varphi(p^a)`$，在 $`p^a\mid v`$ 时恰好省掉这一个因子。故额外损失至多 $`(d_v/\varphi(d_v))^2\ll d_v^{1/6}`$，其余由 $`v/\varphi(v)`$ 和绝对收敛乘积控制，得到 (4)。

## 3. 密度的乘积与例外平方

在 837 式 (4) 的两个和相乘后，同一对本原源的连续积分与 $`q,a`$ 无关。先合并分子，再按 (4) 求和。由 Plancherel 与 Cauchy，若两端密度的二范数分别为 $`\sqrt X a_\chi,\sqrt X b_\psi`$，则这一对的贡献至多常数乘

```math
 X\frac v{\varphi(v)}\,a_\chi b_\psi
 \frac{\sqrt{fg}}L\,d_v^{-1/3}. \qquad (5)
```

含离散近似误差的代价为 $`O(XR^{-4})`$。按 837 式 (2)–(3)，两表各自的连续余项满足 $`\sum_\chi a_\chi\ll\exp(-cH/\log R)`$，只取主部时和为 $`O(1)`$。双因子主部再用 833 第 2 节将 $`g_d,g_b`$ 换成常数，所添误差的归一二范数和 $`O(1/H)`$，包括可能的例外项。

剩下的普通与例外主部在两表中分别为 $`x-y`$ 和 $`\kappa_d(x+y)`$。平方项连同原相位精确相消，仅余 $`4\kappa_d\kappa_b xy`$。若存在例外导子 $`f_*`$，(5) 中 $`\sqrt{fg}/L=1/\sqrt{f_*}`$。由 [Thorner–Zaman 定理 2.6](https://arxiv.org/pdf/2208.11123#page=4)，

```math
 \frac{100}{\sqrt{f_*}(\log f_*)^2}\le1-\beta_*\ll1/\log R.
```

故 $`f_*\ge(\log R)^{3/2}`$ 对充分大参数成立，否则上式矛盾。合计得到

```math
 |B_{\mathcal U_R}(v)|\ll X\frac v{\varphi(v)}
 \left(e^{-cH/\log R}+H^{-1}+(\log R)^{-3/4}\right).
```

由 $`v/\varphi(v)\ll h`$，令 $`c/c_N>N+2`$ 即得 (1)。由 833 式 (1) 及 $`h^2/H=o(h^{-N})`$ 得 (2)。

## 4. 补集上的宽度网格

按 [740 第 3 节](740-height-carrioncrow.md)，$`\mathcal U_R^c`$ 上两种指数和均为 $`O(XR^{-1/2}H^C)`$，$`C`$ 是绝对常数。确实 Dirichlet 逼近给 $`R< q\le X/R`$，误差至多 $`q^{-2}`$。素数端用该节的 Vaughan 界，双因子端用该节盒界，两个边长均超过 $`X^{1/3}`$，乘积至多常数倍的 $`X`$。对角平方修正 $`O(\sqrt X H)`$ 可略。故 Parseval 给

```math
 \sum_{v\in\mathbb Z}|B_{\mathcal U_R^c}(v)|^2\ll X^3R^{-1}H^{2C+2}.
```

对每个归一宽度取网距至多 $`H^{-2}`$ 的均匀网格，共 $`O(H^4)`$ 对。对网点和所有步及中心，以 $`X/H`$ 为阈值，例外数至多 $`O(XR^{-1}H^{2C+9})`$。由于 $`R`$ 超过任意固定对数幂，这比所述上界更小。非例外组用 (1) 补回整圆，再对未归一双因子卷积单调夹逼，素数卷积乘系数变化的代价 $`O(Xh/H^2)`$，如 833。这样得到 (3)，未对弧外积分假设单调。

**核验与下一步。** 一般估计为纸面，Lean 辅助核验系数、平方抵消、夹逼和误差传递等代数。实验核对 4,240 组分子分解与局部界，其中 3,418 组分子和非零。第 (3) 式依然允许指定中心例外。下一步固定幂次分母，检查哪些本原特征能使 (5) 保持较大，尤其核查二幂移位在含大二幂因子的导子上可能集中这一情形。
