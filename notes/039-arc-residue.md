# 039 · 从实零点留数到中心偏差的符号

2026-12-14 · [题面](../README.md) · [前一篇](038-arc-exception.md) · [Lean](../lean/ArcResidue.lean)

[038 式 (7)](038-arc-exception.md) 留下一个可能的实特征自配对。这里给出它的主项，并计算这个主项通过 [032](032-four-factors.md) 的插值后对素数对偏差的影响。后一结论仍需对其余积分作估计。全文没有假设这样的特征必定存在。

## 1. 中心修正

写 $`H=\log n`$、$`h=\log H`$、$`\alpha=1/100`$，沿用 038 的 $`Y=\exp(c_0H/h)`$，按下文再缩小常数 $`c_0`$。只在 [036](036-arc-list.md) 的表中有导子 $`d\le Y`$ 的特征 $`\xi`$ 时作以下定义。它是实特征，且有实单零点

```math
 \beta=1-\lambda/H,\qquad 0<\lambda\le 4\cdot10^6 h .
```

令 $`m_d=d/(d,n)`$，定义

```math
 \theta_d(n)=\xi(-1)\mu(m_d)
   \prod_{\substack{p\mid m_d\\p>2}}\frac1{p-2},\qquad
 K_n=\mathfrak S(n)\theta_d(n)e^{-2\lambda}.
 \qquad (1)
```

乘积只取素数。若无这样的表项，令 $`K_n=0`$。将 038 式 (2) 中的 $`Z_n`$ 去掉这个自配对，记为 $`Z_n^\circ`$。**保留同一批移位**，特别是 $`Y< d_0\le Y^2`$ 的情形仍按 038 选移位，且该表项仍计入中心。

本篇得到下面的纸面蕴含，对每个充分大的偶数和 032 的节点成立，前提中的常数须一致。

```math
 \boxed{\displaystyle
 \max_j\sup_{a+b <1} e^{(1-a-b)s_j}|Z_n^\circ(s_j;a,b)|
 \ll h^4
 \quad\Longrightarrow\quad
 \mathcal B_nD=K_n+o(1).}
 \qquad (2)
```

因此在此条件下，冻结积分的实部满足

```math
 \frac{J(n)}n=\mathfrak S(n)-\frac{M(n)}n+K_n+o(1).
 \qquad (3)
```

这里 $`M(n)`$ 为原题中心主弧项，$`D_m`$ 为对数权素数对计数除以 $`m`$ 再减奇异级数，$`\mathcal B_n`$ 取中心减加权移位平均，见 [031 式 (2)](031-parity-transfer.md)。式 (2) 左侧仍包括弧外积分和中心的大导子配对，尚未证明。

## 2. 从两条狄利克雷级数取留数

简写 $`L(w)=L(w,\xi)`$，定义

```math
 G(w)=\frac{L(w)}{w-\beta},\qquad
 G(\beta)=L'(\beta),\qquad R(z)=\frac{G(\beta+z/H)}{G(\beta)}.
```

取 $`T=H^{1000}`$、$`\eta=10^7h/H`$。按[第 11 章定理 3、4，特别是式 (5) 和 (8)](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf#page=9)，选 $`c_0`$ 足够小，则 $`|\Im w|\le 2T`$、$`\Re w\ge1-2\eta`$ 落在定理 4 的区域内。因为 $`\log(d(2T+4))\le c_0H/h+O(h)`$，此选择可与 038 同时满足。038 式 (4) 迫出的零点在此区域内，由定理 3 及其证明中实零点按重数计数的论证，它只能是上述实单零点。故

```math
 \left|\frac{G'}G(w)\right|\ll \log(d(2T+4))\ll H/h.
 \qquad (4)
```

在距零点不超过 $`1/\log d`$ 处直接扣去极点，余处用 $`1/|w-\beta|\le\log d`$。记 $`U=2^{23}\log h`$。沿线段积分得

```math
 R(0)=1,\qquad R(z)=\exp(O(|z|/h))\quad (|z|\le2U).
```

此处复数的 $`O`$ 表示模长界。$`R`$ 在该圆盘上解析，实轴上取实值。下面始终保留它，因为在实节点上直接用 1 替代会遇到 $`e^U`$ 的放大。

取 $`0\le s\le U`$、$`\delta=s/H`$、$`W(u)=\sum_{lj=u}\mu(l)j^{-\delta}`$。对 $`\Re w>1`$，两条级数分别为

```math
 \sum_{u\ge1}\frac{W(u)\xi(u)}{u^w}=\frac{L(w+\delta)}{L(w)},\qquad
 \sum_{j\ge1}\frac{\Lambda(j)\xi(j)}{j^w}=-\frac{L'}L(w).
```

在 $`\beta`$ 处第一条的留数为 $`A=L(\beta+\delta)/L'(\beta)=\delta R(s)`$，第二条为 $`-1`$。在 $`s=0`$ 时第一条的奇点可去，留数为零。对任何一条的系数 $`b_j`$ 与相应留数 $`B`$，有

```math
 \sum_{j\le x}b_j=B\frac{x^\beta}{\beta}+O(xH^{-240})
 \qquad(n^\alpha/2\le x\le 2n).
 \qquad (5)
```

确实，对一次积分的和 $`\sum_{j\le x}b_j(x-j)`$ 用 038 第 2 节的 Perron 核，截高 $`T`$，从 $`1+1/H`$ 移到 $`1-\eta`$。新竖边和上下横边上到 $`\beta`$ 的距离至少为 $`\eta/2`$，且

```math
 \frac{L(w+\delta)}{L(w)}
 =\left(1+\frac{\delta}{w-\beta}\right)\frac{G(w+\delta)}{G(w)}
 \ll 1,\qquad
 \frac{L'}L(w)\ll H/h
```

由 (4) 可得。原竖边绝对级数至多 $`O(H^2)`$，用 $`|W|\le1`$ 即可。因此对放宽到 $`4n`$ 的上端，积分和为

```math
 B\frac{x^{\beta+1}}{\beta(\beta+1)}
 +O\left(x^2 H^2/T+x^{2-\eta}H+x^2H/T^2\right)
 =B\frac{x^{\beta+1}}{\beta(\beta+1)}+O(x^2 H^{-990}).
```

用步长 $`xH^{-250}`$ 作前向差商。主项差商误差 $`O(xH^{-250})`$，新增区间的绝对和 $`O(xH^{-249})`$，得到 (5)。对第二条只保留带对数的素数，去掉高次幂的代价 $`O(\sqrt x\log^2 x)`$ 也足够。

## 3. 两个乘法变量给出同一个幂

按 [037 第 2 节](037-arc-lift.md) 记

```math
 F_a(t)=\frac Hn\sum_{n^\alpha < p\le n^a}\xi(p)
     \sum_{n^\alpha\le u\le n/p}W(u)\xi(u)e(tpu/n),
 \qquad \alpha\le a\le 1-\alpha .
```

在 $`|t|\le X=H^{26}`$ 上，先对 $`u`$ 用 (5) 分部求和，换元 $`y=pu/n`$。在 $`u`$ 下端可能多一个单点，和 $`O(H n^{-\alpha})`$ 的误差一起吸收。因相位变差至多 $`2\pi X`$，外和只损失 $`H\sum 1/p\ll H`$，所以

```math
 F_a(t)=HA n^{\beta-1}\int_0^1 y^{\beta-1}e(ty)
  \sum_{n^\alpha < p\le\min(n^a,yn^{1-\alpha})}\frac{\xi(p)}{p^\beta}\,dy
  +O(H^{-200}).
```

再用 (5) 的素数版本，权取 $`x^{-\beta}/\log x`$。这里要防止上端的 $`x^{1-\beta}`$ 过大。**先把外面的 $`n^{\beta-1}`$ 乘进误差**，则端点的比值 $`(x/n)^{1-\beta}\le1`$，积分误差只多出有界的 $`\int_{n^\alpha}^n dx/(x\log x)`$。主项中 $`x^{-\beta}x^{\beta-1}=x^{-1}`$，故

```math
 \begin{aligned}
 F_a(t)&=-sR(s)e^{-\lambda}\int_0^1 y^{\beta-1}V_a(y)e(ty)\,dy
   +O(H^{-190}),\\[3pt]
 V_a(y)&=\int_\alpha^{\min(a,1-\alpha+\log y/H)}\frac{dv}{v},
 \end{aligned}
```

反向区间取零。令 $`l_a=\log(a/\alpha)`$，$`I(t)=\int_0^1 e(ty)\,dy`$。对 $`0< y\le1`$ 有 $`|V_a(y)-l_a|\le |\log y|/(\alpha H)`$，且 $`|y^{\beta-1}-1|\le(1-\beta)|\log y|y^{\beta-1}`$。因 $`\beta\ge3/4`$ 时 $`y^{\beta-1}\log y`$ 在此区间的二次范数一致有界，由 Plancherel 得

```math
 \|F_a+sR(s)e^{-\lambda}l_a I\|_{L^2[-X,X]}
 \ll H^{-1+o(1)} .
 \qquad (6)
```

## 4. 补全分母和弧宽

对 $`r\ge1`$ 记 $`m_r=r/(r,n)`$。在 038 式 (7) 中，$`k=dr`$、$`(d,r)=1`$，所以 $`m_k=m_dm_r`$。由 036 第 2 节，$`d>X`$ 最终自动成立。定义

```math
 B_r=\frac{\mu(r)^2c_r(n)}{\varphi(r)^2},\qquad
 C_d=\xi(-1)\frac{d}{\varphi(d)}
     \frac{\mu(m_d)}{\varphi(m_d)}.
```

由 Ramanujan 和公式 $`c_d(n)=\varphi(d)\mu(m_d)/\varphi(m_d)`$ 及互素乘法性，每项系数正好是 $`C_d B_r`$。有 $`|C_d|\ll h`$，$`\sum_r |B_r|\ll h`$，后式见 [033 第 5 节](033-rational-twist.md)。因此两端代入 (6) 的总误差为 $`H^{-1+o(1)}`$。记 $`J_0(T)=\int_{-T}^T|I(t)|^2dt`$，由 $`I(t)^2e(-t)=|I(t)|^2`$，剩下的分母系数为

```math
 C_d\sum_{\substack{(r,d)=1\\ dr\le n^{1/300}}}
 B_r J_0\left(\max\left(0,\frac X{m_dm_r}-1\right)\right).
```

两次补全都给固定负对数幂的误差。

- 对弧宽，$`1-J_0(\max(0,1/v-1))\ll\sqrt v`$ 对 $`v>0`$ 成立。在 $`v\le1/2`$ 处用平方尾积分，其余用 1。又有 $`\sqrt{m_d}/\varphi(m_d)\ll1`$，且

```math
 \sum_r |B_r|\sqrt{m_r}=
 \prod_{p\mid n}\left(1+\frac1{p-1}\right)
 \prod_{p\nmid n}\left(1+\frac{\sqrt p}{(p-1)^2}\right)\ll h .
```

故把 $`J_0`$ 换成 1 只损失 $`O(h^2X^{-1/2})`$，也包括 $`m_d\ge X`$ 时原和为空的情形。

- 对分母，$`\sum_r |B_r|r^{1/h}\ll h^{O(1)}`$。确实，$`p\mid n`$ 时对 $`\sum p^{-1+1/h}`$ 用 036 第 4 节的估计，$`p\nmid n`$ 时乘积一致绝对收敛。因 $`n^{1/300}/d\ge n^{1/600}`$ 最终成立，余尾代价为 $`O(h^{O(1)}e^{-H/(600h)})`$。

完整和为 $`C_d\sum_{(r,d)=1}B_r=\mathfrak S(n)\theta_d(n)`$。逐素数核对如下。若 $`m_d`$ 不是平方自由数，两端同时为零。否则，对 $`p\mid d`$ 且 $`p\mid n`$，$`d/\varphi(d)`$ 中的 $`p/(p-1)`$ 正好补齐奇异级数因子。奇素数在实本原导子中指数至多为 1，因为从模 $`p^j`$ 到模 $`p`$ 的单位群映射的核为奇数阶。故 $`p\mid m_d`$ 且 $`p\mid n`$ 只能是 2，此时 $`1/\varphi(2)=1`$。其余 $`p\mid m_d`$ 都是奇数且不整除 $`n`$，用

```math
 \frac p{p-1}\cdot\frac1{p-1}
 =\left(1-\frac1{(p-1)^2}\right)\frac1{p-2}.
```

保留 $`\mu(m_d)`$ 的符号，由此得到 038 式 (7) 的一致估计

```math
 \boxed{\displaystyle
  K_n\,s^2 R(s)^2 l_a l_b+O(H^{-1/2}).}
 \qquad (7)
```

## 5. 先减去解析函数，再做插值

记 $`\mathcal B'_n`$ 为 038 的删项算子，$`F(z)=\mathcal B'_n F_m(z)`$ 用 032 第 2 节的截断整函数。令

```math
 E(z)=K_n R(z)^2e^{-2\alpha z}
```

在没有小导子表项时恒取零。在 $`|z|\le2U`$ 上，$`F-E`$ 满足 032 式 (4) 的增长界，因为 $`|K_n|\ll h`$、$`|R(z)|\ll1`$、$`2\alpha<199/200`$。

在 032 的每个节点 $`s`$，对矩形和减去 (7) 的主项。若 $`a+b<1`$，由 (2) 的前提以及 036–038 的误差，乘 $`e^{(1-a-b)s}`$ 后所得差的模长为 $`O(h^4)`$。若 $`a+b\ge1`$，直接用矩形和的绝对质量 $`O(h(1+s)^2)`$ 与 (7) 主项的同一上界。故可对差应用 032 式 (7) 的测度估计。该正测度满足 $`\nu_s([v,1-\alpha])=v e^{-sv}`$，因此

```math
 s\int l_a\,d\nu_s(a)
 =s\int_\alpha^{1-\alpha} e^{-sv}\,dv
 =e^{-\alpha s}-e^{-(1-\alpha)s}.
```

双侧积分后，修正项与 $`E(s)`$ 之差为

```math
 K_nR(s)^2\left(-2e^{-s}+e^{-2(1-\alpha)s}\right)\ll h e^{-s}.
```

配合 032 式 (5)、(6) 的误差，在全部节点得到 $`e^s|F(s)-E(s)|\ll h^4(1+U)^2`$。032 第 6 节只用半径 $`2U`$ 内的解析性和增长界，所以把该节的函数换成 $`F-E`$，得到 $`F(0)-K_n=O(h^{-1})`$。再由 032 式 (2) 和 038 式 (6) 恢复所有移位，得本篇 (2)。

例如当 $`d\mid n`$ 时，(1) 的符号为 $`\xi(-1)`$。当 $`m_d=2`$ 或 $`3`$ 时，大小不变而符号相反。由 [004](004-truncation.md) 知 $`K_n\ge0`$ 时 (2) 的前提足以推出原下界。负号情形还需要比较 (3) 的前三项与 $`-1/1152`$，不能直接丢掉 $`K_n`$。

## 6. 核验范围

[ArcResidue.lean](../lean/ArcResidue.lean) 使用 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ArcResidue.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ArcResidue.limit | 已知简单零点时，移位商乘上距零点的复差后取极限 |
| BOC.ArcResidue.normalized | 用补上导数值的差商构造的函数在原点等于 1 |
| BOC.ArcResidue.analytic | 上述函数在对应点的解析性 |
| BOC.ArcResidue.residue | 留数系数的精确分解，包括零移位 |
| BOC.ArcResidue.missing | 缺失奇素数的有限乘积恒等式 |

特征与零点定理、移线、积分估计及 (1)–(7) 的应用仍是纸面推导。下一步从 $`m_d=2,3`$ 的符号反转出发，直接检查冻结命题能否像 [020](020-odd-bias.md) 那样排除某些偶实特征的实零点。冻结命题未证。
