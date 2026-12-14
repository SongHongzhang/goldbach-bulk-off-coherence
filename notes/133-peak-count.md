# 133 · 接近主弧上界的偶数有多少

2026-12-14 · [题面](../README.md) · [锐上界](129-arc-peak.md) · [差额](130-peak-loss.md) · [均方输入](096-step-recovery.md) · [Lean](../lean/PeakCount.lean)

取 $`H=\log X,\ h=\log H`$，固定 $`\delta>0`$。沿用 130 的差额

```math
 \Delta(n)=U_{B_{\log n}}(Q_n)-2C_2-([K_c]-[K_s]),\qquad
 \mathcal N_\delta(X)=\{X< n\le2X:2\mid n,\ \Delta(n)\le\delta\}.
```

这里及下文 $`[K_c],[K_s]`$ 随 $`n`$ 变化。令 $`a=e^{-\delta},\ b=q_0+C_T,\ k=b\delta+\delta^2`$，常数见 129。本篇的第一个纸面结论是

```math
 \log|\mathcal N_\delta(X)|=(1-a)H-ak\,H/h+O_\delta(H/h^2).\qquad (1)
```

第二个结论用到 [Zhou 等的定理 1.1](https://hexagonmath.org/pdf/2612.01454v1#page=2)，假设 Dirichlet GRH。若 $`\delta>\log(8/5)`$，则除去该集合中至多 $`O_\delta(\exp(-H/h^2))`$ 的比例，真实题面积分满足

```math
 \frac{J(n)}n=e^\gamma(h-\delta+k/h)
             -U_{B_{\log n}}(Q_n)+\delta+O_\delta(h^{-2}).\qquad (2)
```

其中受限和可直接用 129 式 (2) 展开。右侧首项合计为 $`(e^\gamma-3+2\log 2)h`$，系数为正。因此这部分偶数最终满足原题要求。以下隐常数可依赖固定的 $`\delta`$。

## 1. 把差额换成逐素数的代价

只为计数起见，令 $`M=\{p\le H:p\nmid n\},\ E=\{p>H:p\mid n\}`$，并仍记 $`r=h\sum_M1/p,\ s=h\sum_E1/p`$。与 130 相比，分界点移动了 $`O(1)`$，至多影响 $`O(1)`$ 个每项 $`O(h/H)`$ 的素数，且 $`\log\log n=h+O(1/H)`$。下文保留实际的 $`Q_n`$ 和受限和。由 130，集合内 $`r=O_\delta(1)`$，而 $`s\le1+O(1/H)`$。

设 $`\eta=a/8,\ Y=Hh^2`$。在 $`p\le Y`$ 上定义正权

```math
 w(p)=
 \begin{cases}
 h/(2p),& p<\eta H,\\[3pt]
 (h+b-\log(p/H))/p,&p\ge\eta H .
 \end{cases}
```

记 $`A=\{p\le Y:p\mid n\}`$，定义 $`W(A)=\sum_{p\le H}w(p)-\sum_{p\in A}w(p)`$。则对 $`r`$ 有界的偶数，

```math
 \Delta(n)\ge W(A)-O(h^{-2}).\qquad (3)
```

更准确地，令 $`m=h\sum_{p\in M,\ p<\eta H}1/p`$，则 $`|\Delta(n)-W(A)|\ll m+h^{-2}`$。

为证这两式，使用 130 式 (3)。对 $`\eta H\le p\le Y`$，有

```math
 U_{B_{\log n}}(Q_n/p)=h+b-\log(p/H)+O(1/h).
```

事实上 $`Q_n/p`$ 介于常数倍的 $`H/h^2`$ 和 $`H`$ 之间，129 的无限制和误差足够小。删去大于 $`\log n`$ 的素因子只涉及 $`O(H/h)`$ 个素数，每个素数的余因子有界，代价 $`O(1/h)`$。两素数均在此范围时，双项中 $`Q_n/(pq)`$ 有界。新增素数中 $`p>Y`$ 的总线性贡献至多为 $`O(h\sum_{p\in E,\ p>Y}1/p)=O(h^{-2})`$，由对数预算即得。

每个小于 $`\eta H`$ 的缺失素数的实际一次权至少为 $`(h-O(1))/p`$，由 130 的位置权下界可知。含这些素数的二次项合计 $`O(m/h)`$，因为余因子和至多 $`O(h)`$，所有变化素数倒数和为 $`O(1/h)`$。其余二次项合计 $`O(h^{-2})`$。移位周期项非负，至多 $`O(m/h+h^{-2})`$，对大于等于 $`\eta H`$ 的素数用了 $`r_p\gg h`$，这里 $`r_p`$ 为 2 模 $`p`$ 的阶。因此给小素数只记一半一次权足以得到 (3)，保留两侧误差则得其后的估计。

## 2. 定位截点，并给出足够多的偶数

对 $`z`$ 在 $`a`$ 附近的固定闭区间内，取该区间包含于 $`(\eta,1)`$。写 $`u=-\log z`$。由 129 的素数定理和分部求和，

```math
 W(B_{zH})=\int_{-u}^0\frac{h+b-v}{h+v}\,dv+O(h^{-4})
 =u+\frac{bu+u^2}{h}+O(h^{-2}).
```

取 $`z=a\exp(k/h)`$，则 $`W(B_{zH})=\delta+O(h^{-2})`$。把 $`z`$ 再乘 $`\exp(C/h^2)`$ 得 $`z_+`$，其中 $`C`$ 是充分大的固定常数。任何 $`\prod_{p\le z_+H}p`$ 的倍数都有 $`m=0`$、$`r`$ 一致有界，且 $`W(A)\le W(B_{z_+H})`$。上式积分上限不变、下限增加 $`C/h^2`$，被积函数一致趋于 1。故这些倍数在目标区间内均合格。由素数定理，它们的个数为

```math
 \exp\big(H-zH+O(H/h^2)\big).
```

## 3. 偏离截点的集合如何求和

取 $`I=B_{zH}`$。把 $`w`$ 的第二段延拓到实数，令

```math
 \lambda=\log(zH)/w(zH)\sim aH,\qquad
 g(p)=|\log p-\lambda w(p)|,\qquad
 G(A)=\sum_{p\in A\triangle I}g(p).
```

$`\log p-\lambda w(p)`$ 在第二段严格递增，在第一段严格为负。因此逐个素数比较得精确恒等式

```math
 \sum_{p\in A}\log p=\vartheta(zH)+\lambda(W(I)-W(A))+G(A).
```

对合格偶数，由 (3) 得

```math
 \sum_{p\in A}\log p\ge zH+\lambda(\delta-\Delta(n))+G(A)-O(H/h^2).\qquad (4)
```

现在证明 $`\sum_{p\le Y}\exp(-g(p)/2)\ll H/h^2`$。在 $`\eta H\le p\le2H`$ 上对实变量求导，$`(\log x-\lambda w(x))'\gg h/H`$。故 $`g(p)\gg h|p/H-z|`$。从截点往两侧划分长度 $`H/h`$ 的区间，由 129 的定量素数定理，每段至多 $`O(H/h^2)`$ 个素数，乘以几何衰减后求和即可。在其余范围 $`g(p)\gg h`$，总共至多 $`Hh^2`$ 项，也满足所需界。

具有集合 $`A`$ 的整数必为 $`\prod_{p\in A}p`$ 的倍数，个数至多 $`2X\exp(-\sum_{p\in A}\log p)`$。而

```math
 \sum_{A\subseteq B_Y}e^{-G(A)/2}
 =\prod_{p\le Y}(1+e^{-g(p)/2})\le\exp(O(H/h^2)).
```

合用 (4) 即得 (1) 的上界。若只计 $`G(A)+\lambda(\delta-\Delta(n))>C' H/h^2`$ 的偶数，还可多提出 $`\exp(-C'H/(2h^2))`$。与第 2 节的下界比较，取充分大的 $`C'`$，除去至多 $`O(\exp(-H/h^2))`$ 的比例后，

```math
 G(A)\ll H/h^2,\qquad \Delta(n)=\delta+O(h^{-2}).\qquad (5)
```

## 4. 典型整数的完整奇异级数

只看 (5) 中的整数。在 $`p<\eta H`$ 时 $`g(p)\gg Hh/p`$，在 $`H< p\le Y`$ 时 $`g(p)\gg_\delta h`$，因为 $`z\to a<1`$。加上 $`Y`$ 以上的对数预算，得到 $`m+s\ll h^{-2}`$。中间部分满足

```math
 h\sum_{\substack{p\in A\triangle I\\\eta H\le p\le H}}\frac1p\ll1/h.
```

事实上，距 $`zH`$ 不到 $`H/h`$ 的部分直接数素数。更远的部分每个 $`g(p)`$ 至少为固定正数，故两部分各有 $`O(H/h^2)`$ 个素数。由 (3) 后的双侧估计及 (5)，

```math
 \begin{aligned}
 \delta&=r+\sum_{\substack{p\in M\\p\ge\eta H}}\frac{b-\log(p/H)}p+O(h^{-2})\\[3pt]
 &=r+\int_{\log z}^0\frac{b-v}{h+v}\,dv+O(h^{-2})
 =r+\frac{b\delta+\delta^2/2}{h}+O(h^{-2}).
 \end{aligned}
```

第二步才用 $`I`$ 取代实际集合，因这次求和比上一式中的倒数权小一个 $`h`$ 因子。由 [132 第 2 节](132-ratio-edge.md) 的 Mertens 乘积精度，基准奇异级数为 $`e^\gamma h(1+O(h^{-5}))`$，大于 $`H`$ 的未选素数的尾因子只改动 $`O(1/H)`$ 的相对量。改变整除状态时，每个素数给对数带来 $`\pm(1/p+O(1/p^2))`$。小于 $`\eta H`$ 的缺失素数倒数和为 $`O(h^{-3})`$，其余变化素数的平方倒数和为 $`O(1/H)`$。于是

```math
 \mathfrak S(n)=e^\gamma h\exp(-r/h+O(h^{-3}))
 =e^\gamma(h-\delta+k/h)+O(h^{-2}).\qquad (6)
```

注意 $`k`$ 中的 $`\delta^2`$ 同时来自倒数和的修正和指数展开。

## 5. 何时可以加入真实素数配对

这里单独引入外部均方结果。沿用 [096 第 1 节](096-step-recovery.md) 的 GRH 前提和 $`R_\Lambda`$。由上述 Zhou 等的定理，对固定 $`\varepsilon>0`$，

```math
 \sum_{X/2\le m\le3X}
 \left|\frac{R_\Lambda(m)-m\mathfrak S(m)}X\right|^2
 \ll_\varepsilon X^{3/8+\varepsilon}.
```

以 $`h^{-2}`$ 为阈值，超出的整数至多 $`O_\varepsilon(h^4 X^{3/8+\varepsilon})`$。对任一固定移位，平移是单射，全部移位加上中心至多损失 $`O(H)`$ 倍。若 $`1-a>3/8`$，选 $`0<\varepsilon<1-a-3/8`$，由 (1) 得例外比例小于 $`\exp(-H/h^2)`$。余下整数同时满足

```math
 R_w(n)/n=\mathfrak S(n)+O(h^{-2}),\qquad
 AR_w/n=A\mathfrak S+O(h^{-2}).
```

确实，去掉高次素数幂、立方截断以下的素数及 $`n`$ 以上至 $`n+\sqrt n`$ 的端点，归一化代价为 $`O(X^{-1/2}H^3)`$。将 $`m/n`$ 换成 1 的误差也足够小，因 $`\mathfrak S(m)\ll h`$。

对满足 (5) 的整数，$`A\mathfrak S=2C_2+O(h^{-2})`$。移位数的奇素因子只可能来自 $`M`$ 或大于 $`H`$。前者中小于 $`\eta H`$ 的部分总倒数和为 $`O(h^{-3})`$，其余每个移位的总倒数和为 $`O(1/h)`$，由对数预算即得。展开乘积，非空部分由这些倒数和控制。对 $`p\ge\eta H`$ 求平均时用 [108 第 1 节](108-split-spectrum.md) 的乘法阶估计，

```math
 \sum_{\eta H\le p\le3X}\frac1p\left(\frac1{r_p}+\frac1{L_n}\right)
 \ll_\eta H^{-1/3}+h/H.
```

最后由 [001](001-multiples-of-six.md) 的全圆恒等式和截平误差 $`O(1/H)`$，代入 (5)、(6) 及差额定义即得 (2)。两个 $`2C_2`$ 正好消去。

## 6. 适用范围

[PeakCount.lean](../lean/PeakCount.lean) 在 [009](009-marks.md) 的环境严格通过，只用标准三公理。BOC.PeakCount.dual 核验有限和中带约束的下界，partition 验证对子集指数权求和的乘积估计，price、shifted、signed、squareTail 核验单项比较、截点代换、主项合并和平方和截尾。其余是纸面推导。(1) 与第 4 节不需要 GRH，(2) 使用的外部均方估计未在本地形式化。

当 $`\delta\le\log(8/5)`$，(1) 的主指数不超过 $`3/8`$，上面的全局均方界无法排除整族都是例外。即使在 (2) 适用的范围内，也没有控制每一个整数。这两处仍与题面的逐偶数要求有距离。
