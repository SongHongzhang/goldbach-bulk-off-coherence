# 055 · 每个指定余类中的素数对渐近式

2026-12-14 · [题面](../README.md) · [前一篇](054-residue-energy.md) · [Lean](../lean/ResidueMain.lean)

[054](054-residue-energy.md) 控制了辅助圆上的次弧。现在计算其余部分。得到的渐近式保留可能的实零点和完整奇异级数，允许在给定的大模数下**任意指定一个目标余类**。例外数目相对于这条数列的长度计算。

## 1. 结论

取充分大的偶数 $`n`$，令 $`H=\log n`$、$`h=\log H`$、$`z=H/h^3`$、$`Y=\exp(c_0 H/h)`$。沿用 [041](041-progression-mean.md) 的选择，再将固定的 $`c_0>0`$ 取充分小。若 [036](036-arc-list.md) 的表中有导子 $`d\le Y`$ 的特征 $`\xi`$，用 [038](038-arc-exception.md) 的实零点 $`\beta=1-\lambda/H`$，$`0<\lambda\le4\cdot10^6 h`$。若无此项则取 $`d=1`$，下文含该特征的贡献一概取零。设

```math
 D=\mathrm{lcm}\left(d,\prod_{p\le z}p\right),\qquad
 \mathcal R(m)=\sum_{p+p'=m}\log p\log p',
```

其中 $`p,p'`$ 为素数，按有序对求和。若 $`d>1`$，用 041 的

```math
 b=d/(d,m),\qquad \theta_d(m)=
 \xi(-1)\mu(b)\prod_{\substack{p\mid b\\p>2}}\frac1{p-2}.
```

**纸面结论。** 对每个偶余类 $`t\bmod D`$，在 $`n/2\le m\le3n`$、$`m\equiv t\bmod D`$ 中，除至多 $`O(n/(D H^{80}))`$ 个整数外，有

```math
 \frac{\mathcal R(m)}m
 =\mathfrak S(m)
 \left(1+\theta_d(m)\,\mathrm B(\beta,\beta)m^{2\beta-2}\right)
 +O(H^{-10}).
 \qquad (1)
```

这里 $`\mathrm B(\beta,\beta)=\int_0^1 v^{\beta-1}(1-v)^{\beta-1}\,dv`$。例外集合可以随余类改变，常数一致。表、导子和零点在整段上都由 $`n`$ 决定。没有要求 [039 的剩余积分估计](039-arc-residue.md)。

## 2. 一个输入余类的主项

沿用 054 的 $`R=H^{200}`$、$`S_a,G_t`$ 和半径 $`2DR/n`$ 的有理弧。由素数定理，

```math
 (1+o(1))z\le\log D,\qquad
 \log(Dq)\le2c_0 H/h\quad(q\le R).
```

所以 $`D\le n^{1/10}`$，这些弧两两不交。对模 $`Dq`$ 的每个单位类 $`v`$ 和 $`0\le x\le3n`$，有

```math
 \sum_{\substack{p\le x\\p\equiv v\bmod Dq}}\log p
 =
 \frac{x-\xi(v)x^\beta/\beta}{\varphi(Dq)}
 +O\left(\frac{n H^{-1500}}{\varphi(Dq)}\right).
 \qquad (2)
```

这里 $`d=1`$ 时只留 $`x`$。说明误差余量的来源。对 $`x\ge P=(n/2)^{1/100}`$ 用 [Tao 讲义的定量 Linnik 定理 2](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/)。在有或没有例外零点的两种情形，$`\log x/\log(Dq)\ge h/(220c_0)`$，故取 $`c_0`$ 充分小能使定理本身的两项相对误差都是 $`O(H^{-3000})`$。这里把例外参数阈值固定为小于 $`e^{-1}`$ 的充分小常数。$`d>1`$ 时 $`(1-\beta)\log(Dq)\le8\cdot10^6c_0`$，可以用例外情形。该特征已由模 $`D`$ 诱导。

若 $`d=1`$，则 $`Dq\le Y`$。如果定理对模 $`Dq`$ 出现另一个实零点 $`\beta'`$ 且 $`(1-\beta')H\le2000h`$，像 041 第 3 节那样乘特征后对单位类求和，再取 $`[P,2P)`$ 的差，会得到模长 $`\gg P H^{-20}`$ 的素数对数权特征和。其本原来源若不在表中，分部求和只给 $`O(PH^{-169})`$，矛盾。所以这个零点若存在，在全段上 $`x^{\beta'}/\beta'\ll n H^{-2000}`$。删去素数幂及对 $`x< P`$ 用端点单调性都在 (2) 的误差内。

令 $`\theta=b'/q+\eta`$，$`(b',q)=1`$，$`|\eta|\le2DR/n`$。重新记 $`b'`$ 为弧的分子以区别于第 1 节的 $`b`$。设

```math
 V_\gamma(\eta)=\int_0^{3n} x^{\gamma-1}e(x\eta/D)\,dx,\qquad
 A_a=\sum_{\substack{v\bmod Dq,\ (v,Dq)=1\\v\equiv a\bmod D}}
 e(b'v/(Dq)).
```

因为 $`\xi(v)=\xi(a)`$，将 (2) 分部求和再合并单位类，得

```math
 S_a(\theta)=
 \frac{A_a}{\varphi(Dq)}\big(V_1(\eta)-\xi(a)V_\beta(\eta)\big)
 +O\left(\frac{nH^{-1250}}{\varphi(D)}\right).
 \qquad (3)
```

分部求和只损失 $`O(R)`$，每个模 $`D`$ 的单位类有 $`\varphi(Dq)/\varphi(D)`$ 个单位提升，整除 $`q`$ 的素数另计至多 $`\log q`$。每端主项为 $`O(n/\varphi(D))`$，所有弧总长 $`O(DR^3/n)`$，且 $`D/\varphi(D)\ll h`$。在 $`G_t`$ 中换掉两端再积分，误差为 $`O(nH^{-600})`$。

## 3. 哪些分母留下来

若有素数 $`p\mid(q,D)`$，对 $`A_a`$ 中的 $`v`$ 平移 $`Dq/p`$。平移量是 $`D`$ 和每个整除 $`Dq`$ 的素数的倍数，因此置换了求和集合。每项乘 $`e(b'/p)\ne1`$，故 $`A_a=0`$。

若 $`(q,D)=1`$，取整数 $`u,w`$ 使 $`qu+Dw=1`$。由中国剩余定理及 Ramanujan 和，

```math
 A_a=\mu(q)e(b'au/D).
```

两个输入类 $`a,a'`$ 满足 $`a+a'\equiv m\bmod D`$。把两端相位乘以 $`e(-mb'/(Dq))`$，恰好得到 $`e(-mb'w/q)`$。对既约分子求和得 $`c_q(m)`$，这里 $`w`$ 是模 $`q`$ 的单位。在 $`q=1`$ 处同样得到因子 1。

记 $`\mathfrak S_D(t)`$ 为 041 式 (4) 的有限局部乘积，$`\mathbb E_t`$ 为对可配单位类的均匀平均，令 $`b_t=\mathbb E_t\xi(a)`$。由该文式 (5)，

```math
 |b_t|\ll H^{-100},\qquad
 \mathbb E_t[\xi(a)\xi(t-a)]=\theta_d(m).
```

第一式用到 $`b_t=O(d^{-1/2})`$ 及 036 中 $`d`$ 超过任意固定对数幂。于是弧内贡献除去 (3) 的误差后为

```math
 \begin{aligned}
 &\frac{\mathfrak S_D(t)}D
 \sum_{\substack{q\le R\\(q,D)=1}}
 \frac{\mu(q)^2 c_q(m)}{\varphi(q)^2}\\[3pt]
 &\quad{}\cdot\int_{|\eta|\le2DR/n}
 \big(V_1^2-2b_t V_1V_\beta+\theta_d(m)V_\beta^2\big)
 e(-m\eta/D)\,d\eta .
 \end{aligned}
 \qquad (4)
```

## 4. 先把积分延长，再恢复完整奇异级数

对 $`9/10\le\gamma\le1`$，有

```math
 |V_\gamma(\eta)|\ll n^\gamma
 (1+n|\eta|/D)^{-\gamma}.
```

当 $`n|\eta|>D`$ 时，在 $`D/|\eta|`$ 处分开，前段取绝对值，后段对单调权分部积分。其余直接估计。由此 (4) 中延长到实轴的代价在积分内为 $`O(DnR^{-4/5})`$。对于 $`m\asymp n`$，所有分母的绝对系数和满足

```math
 \sum_{q\ge1}\frac{\mu(q)^2|c_q(m)|}{\varphi(q)^2}
 \ll \frac m{\varphi(m)}\ll h.
```

故延长与删去一阶项的合计代价为 $`O(nH^{-90})`$。将 $`\eta`$ 换为 $`D`$ 乘一个新变量，用傅里叶反演计算卷积。对 $`0< m\le3n`$，

```math
 \int_{\mathbb R} V_\gamma(\eta)^2 e(-m\eta/D)\,d\eta
 =D\int_0^m v^{\gamma-1}(m-v)^{\gamma-1}\,dv
 =D m^{2\gamma-1}\mathrm B(\gamma,\gamma).
 \qquad (5)
```

权函数平方可积，卷积连续，变换的平方绝对可积，故包括 $`m=3n`$ 的端点。$`\gamma=1`$ 时右边就是 $`Dm`$。

还要把 (4) 中的 $`q`$ 和延长到无穷。对平方自由 $`q`$ 写 $`g=(q,m)`$、$`q=gb`$，则 $`|c_q(m)|=\varphi(g)`$。抽出 $`\sqrt{q/R}`$，用 $`\sum_b\mu(b)^2\sqrt b/\varphi(b)^2<\infty`$，尾项绝对值至多为

```math
 \ll R^{-1/2}\sum_{\substack{g\mid m\\(g,D)=1}}
 \frac{\sqrt g}{\varphi(g)} .
 \qquad (6)
```

对固定的 $`t`$，满足 $`g\mid m`$ 的频率至多为 $`O(1/g+D/n)`$。所以右边除数和在这条数列上的平均满足

```math
 \ll
 \sum_{g\le3n}\frac1{\sqrt g\,\varphi(g)}
 +\frac Dn\sum_{g\le3n}\frac{\sqrt g}{\varphi(g)}
 \ll 1+\frac{Dh}{\sqrt n}\ll1 .
```

这里用 $`g/\varphi(g)\ll1+\log\log(3g)`$。由 (6)，尾项超过 $`H^{-20}`$ 的和数至多 $`O(n/(D H^{80}))`$ 个。延长后有精确欧拉乘积

```math
 \mathfrak S_D(t)
 \sum_{\substack{q\ge1\\(q,D)=1}}
 \frac{\mu(q)^2 c_q(m)}{\varphi(q)^2}=\mathfrak S(m).
```

合并 (4)、(5)、(6) 与 054 式 (2) 的例外估计。整圆中漏掉的整除 $`D`$ 的素数贡献 $`O(H^3)`$，可吸收。除以 $`m\ge n/2`$，得到 (1)。

## 5. 用同一个中心处理全部移位

对 $`n/2\le m\le3n`$，有

```math
 \mathrm B(\beta,\beta)m^{2\beta-2}
 =e^{-2\lambda}+O(h/H).
```

因为 $`\log(m/n)`$ 有界，Beta 积分对参数在 $`[9/10,1]`$ 上有一致有界的导数。于是 (1) 中用 $`e^{-2\lambda}`$ 代替该因子只增加 $`O(h^2/H)`$ 的绝对误差。

在 $`n\le m\le2n`$ 的一个固定目标余类中，要求 (1) 对 $`m`$ 和全部 $`m\pm2^i`$ 同时成立，其中 $`1\le i\le L_{2n}`$，$`L`$ 为题面长度。每个移位把原数列平移到另一个固定余类，所有平移后的位置仍在 $`[n/2,3n]`$ 中。取并集后，例外至多 $`O(n/(D H^{79}))`$ 个。下一步将这个同时成立的估计代回冻结积分，检查主弧在同一目标余类中的波动。

## 6. 核验范围

[ResidueMain.lean](../lean/ResidueMain.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ResidueMain.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ResidueMain.cancel | 置换使各项乘同一个非平凡因子时总和消失 |
| BOC.ResidueMain.crt | 两端与输出相位合并后的整数恒等式 |
| BOC.ResidueMain.pair | 展开两个特征扰动的有限和 |
| BOC.ResidueMain.average | 用除数的出现频率界估计非负权和 |

Linnik 定理的应用、积分反演、尾项及 (1) 的解析结论均为纸面证明。例外集仍可能非空，冻结命题未证。
