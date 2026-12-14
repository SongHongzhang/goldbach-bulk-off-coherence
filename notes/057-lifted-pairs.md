# 057 · 按两条本原特征合并全部分母

2026-12-14 · [题面](../README.md) · [前一篇](056-progression-spread.md) · [Lean](../lean/LiftedPairs.lean)

[054](054-residue-energy.md) 的辅助圆保留大模数，但附加分母只取到固定对数幂。本篇回到素数和本身，把每一对本原特征在不同分母上的贡献合并。目标是把分母范围推到远大于对数幂的位置，同时让总误差只损失一个 $`\log\log n`$ 因子。

这类广义奇异级数用于 Goldbach 例外集问题已有先例，背景见 [The exceptional set of the Goldbach problem，第 6 节](https://arxiv.org/pdf/2607.27282#page=21)。下文给出所用粗界的直接推导，允许存在实例外零点。

## 1. 一个与弧宽无关的系数和

设 $`n`$ 充分大，$`H=\log n`$、$`h=\log H`$，$`n/2\le m\le3n`$ 为偶数。取 $`1\le Q\le n^{1/8}`$。本原特征 $`\chi,\psi`$ 的导子分别为 $`d,f\le Q`$，允许导子 1。对 $`q`$ 是两导子的公倍数时，记 $`\chi_q,\psi_q`$ 为诱导特征，令

```math
 C_q(\chi,\psi;m)=
 \frac{\tau(\overline{\chi_q})\tau(\overline{\psi_q})}{\varphi(q)^2}
 \sum_{a\bmod q}^{*}\chi(a)\psi(a)e(-ma/q).
 \qquad (1)
```

星号表示单位类，$`e(x)=\exp(2\pi i x)`$，$`\tau`$ 为 Gauss 和。其他 $`q`$ 定义系数为零。则

```math
 \sum_{q\le Q}|C_q(\chi,\psi;m)|
 \ll h\,\frac{(d,f)}{\sqrt{df}}.
 \qquad (2)
```

先设 $`L=\mathrm{lcm}(d,f)`$，写 $`q=Lr`$。由 [Montgomery–Vaughan 第 9 章定理 9.7、9.10](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/13.0_pp_282_325_Primitive_characters_and_Gauss_sums.pdf#page=8)，

```math
 \tau(\overline{\chi_q})=\mu(q/d)\overline{\chi(q/d)}
 \tau(\overline\chi),\qquad |\tau(\overline\chi)|=\sqrt d.
```

非零时 $`r`$ 平方自由，且 $`(r,L)=1`$，因为 $`r`$ 同时整除 $`q/d`$ 和 $`q/f`$。在 (1) 的和中用中国剩余定理。模 $`r`$ 的部分是 $`c_r(m)`$，乘上一个单位不会改变 Ramanujan 和。模 $`L`$ 的部分直接用 $`\varphi(L)`$。故

```math
 |C_{Lr}|\le
 \frac{\sqrt{df}}{L}\frac{L}{\varphi(L)}
 \frac{\mu(r)^2|c_r(m)|}{\varphi(r)^2}.
```

这里不能忘记 $`(r,L)=1`$。将 $`r`$ 的和延长到无穷后，与 $`L/\varphi(L)`$ 相乘，局部因子满足

- $`p\mid L`$ 时只出现 $`p/(p-1)`$。
- $`p\nmid L`$ 但 $`p\mid m`$ 时仍是 $`1+1/(p-1)=p/(p-1)`$。
- 其余为 $`1+1/(p-1)^2`$，乘积有界。

总计至多为常数乘 $`Lm/\varphi(Lm)\ll h`$，由 [Mertens 公式](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 即得。又 $`\sqrt{df}/L=(d,f)/\sqrt{df}`$，证明 (2)。

## 2. 从特征函数的误差到整个弧内积分

取素数和 $`S(\alpha)=\sum_{p\le3n}(\log p)e(p\alpha)`$。在单位圆上以所有既约分数 $`a/q`$、$`q\le Q`$ 为中心，取半径 $`Q/n`$ 的弧，记并集为 $`\mathcal M`$。这些弧互不相交。定义

```math
 F_\chi(v)=\frac1n\sum_{Q< p\le3n}(\log p)\chi(p)e(pv/n),
 \qquad
 \mathcal N(F)=\sum_{d\le Q}\sum_{\chi\bmod d}^{*}
 \|F_\chi\|_{L^2[-Q,Q]}.
```

此处特征上的星号表示本原。对任意两族这样的平方可积函数，令

```math
 \mathcal T_m(F,G)=
 \sum_{\chi,\psi}\sum_{q\le Q} C_q(\chi,\psi;m)
 \int_{-Q}^Q F_\chi(v)G_\psi(v)e(-mv/n)\,dv .
```

由 (2) 和 Cauchy–Schwarz，

```math
 |\mathcal T_m(F,G)|\ll h\,\mathcal N(F)\mathcal N(G).
 \qquad (3)
```

对上述真实素数和，精确到小误差有

```math
 \frac1n\int_{\mathcal M} S(\alpha)^2e(-m\alpha)\,d\alpha
 =\mathcal T_m(F,F)+O(Q^4 H^2/n).
 \qquad (4)
```

先去掉 $`p\le Q`$，其绝对质量至多 $`QH`$，弧长合计 $`O(Q^3/n)`$。剩下每个素数都是模 $`q`$ 单位。在 $`\alpha=a/q+v/n`$ 对 $`a`$ 作乘法特征展开，系数为 $`\tau(\overline{\chi_q})F_\chi(v)/\varphi(q)`$，这里素数和已除以 $`n`$。平方并求和即得 (4)。

若 $`G`$ 是一组候选主项，由双线性可得

```math
 |\mathcal T_m(F,F)-\mathcal T_m(G,G)|
 \ll h\,\mathcal N(F-G)
 \big(2\mathcal N(G)+\mathcal N(F-G)\big).
 \qquad (5)
```

这里需要控制范数之和。若只知道每个特征分别很小，直接乘上特征数就可能超出预算。

## 3. 只留主特征和至多一个实特征时

设 $`Q\ge H^3`$。令 $`\chi_0`$ 是导子 1 的特征。允许另取一个实本原非主特征 $`\xi`$，导子 $`d`$ 满足 $`d\ge H^2`$、$`Q/d\ge H^2`$，并取实数 $`9/10\le\beta<1`$。设

```math
 I_\gamma(v)=\int_0^3 x^{\gamma-1}e(vx)\,dx,\qquad
 G_{\chi_0}=I_1,\qquad G_\xi=-n^{\beta-1}I_\beta,
```

其余全为零。没有 $`\xi`$ 时也删掉它的贡献。由 Plancherel，$`\mathcal N(G)\ll1`$。当 $`Q/d\ge\exp(h^2)`$（无实特征时要求 $`Q\ge\exp(h^2)`$）时，可以直接得到

```math
 \mathcal T_m(G,G)=
 \frac mn\,\mathfrak S(m)
 \left(1+\theta_d(m)\mathrm B(\beta,\beta)m^{2\beta-2}\right)
 +O(h/H).
 \qquad (6)
```

下面给出更精确的尾项。混合项由 (2) 至多为 $`O(h/\sqrt d)`$。实特征自配对的非零分母只能是 $`q=dr`$，$`r`$ 平方自由且与 $`d`$ 互素，此时

```math
 C_{dr}(\xi,\xi;m)=
 \xi(-1)\frac{d\,c_d(m)}{\varphi(d)^2}
 \frac{\mu(r)^2 c_r(m)}{\varphi(r)^2}.
```

若 $`c_d(m)=0`$，系数当然也为零。将 $`r`$ 延长到无穷，得到 $`\mathfrak S(m)\theta_d(m)`$，因为对 $`b=d/(d,m)`$，

```math
 \frac{d\,c_d(m)}{\varphi(d)^2}
 =\frac d{\varphi(d)}\frac{\mu(b)}{\varphi(b)},\qquad
 \theta_d(m)=\xi(-1)\mu(b)
 \prod_{\substack{p\mid b\\p>2}}\frac1{p-2}.
```

逐素数除以 $`\mathfrak S_d(m)`$ 就得到后一个因子，素数 2 处用 $`m`$ 偶。主特征自配对同理得到 $`\mathfrak S(m)`$。

设 $`Z=Q/d`$，无实特征时取 $`Z=Q`$。实际上有

```math
 \mathcal T_m(G,G)-\frac mn\mathfrak S(m)
 \left(1+\theta_d(m)\mathrm B(\beta,\beta)m^{2\beta-2}\right)
 \ll h\left(Z^{-1/h}+Q^{-4/5}+d^{-1/2}\right),
 \qquad (7)
```

没有实特征时去掉最后的 $`d^{-1/2}`$。对分母尾项插入 $`r^{1/h}Z^{-1/h}`$ 得到第一项。与第 1 节的乘积相比，$`p\nmid m`$ 的因子仍绝对收敛；对 $`p\mid m`$，有

```math
 \sum_{p\mid m}\frac{p^{1/h}-1}{p-1}\ll1 .
```

对 $`p\le H`$ 用 $`p^{1/h}-1\le\exp(1)(\log p)/h`$，随后用 Mertens 带对数估计。超过 $`H`$ 的素因子至多 $`O(H/h)`$ 个，每项为 $`O(1/H)`$。因而加权乘积仍为 $`O(h)`$。由 [055 第 4 节](055-residue-main.md) 的积分尾界及卷积公式得到第二项及 (7) 的主项。

## 4. 核验范围

[LiftedPairs.lean](../lean/LiftedPairs.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/LiftedPairs.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.LiftedPairs.outside | 从两个非零提升所需的互素性推出外部因子与最小公倍数互素 |
| BOC.LiftedPairs.conductorRatio | 导子公因子比值的变换 |
| BOC.LiftedPairs.coefficient | 对单个分母使用分子上界后的系数比较 |
| BOC.LiftedPairs.tensor | 单对特征的绝对值和界传递到全体配对 |
| BOC.LiftedPairs.replace | 有序乘积替换的误差恒等式 |

Gauss 和的应用、欧拉乘积、傅里叶积分和 (2)–(7) 为纸面证明。下一步用零点密度估计检验 $`\mathcal N(F-G)`$。冻结命题未证。
