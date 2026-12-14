# 138 · 从短等差段恢复指定中心的主弧

2026-12-14 · [题面](../README.md) · [主弧](001-multiples-of-six.md) · [等差段](134-mod-pair.md) · [Lean](../lean/ShortProject.lean)

假设 Dirichlet GRH。对每个充分大的偶数 $`n`$，写 $`H=\log n,\ Q=Q_n,\ B=H^8`$。用 [001](001-multiples-of-six.md) 的全圆系数 $`R_w`$ 和主弧系数 $`M`$，二者在各点均用同一组素数 $`P_n`$。取实光滑函数 $`\eta`$，支撑在 $`[-1,1]`$，积分为 1。写

```math
 T_0(x)=\mathbf1_{x\ge1}\int_{-x}^x
 \left(\frac{\sin\pi u}{\pi u}\right)^2du,\qquad
 w_r=\frac{\eta(r/B)}B
 \sum_{d\le Q}\mu^2(d)T_0(Q/d)c_d(r).
```

对全部偶数 $`|v-n|\le\sqrt n`$ 同时有

```math
 \boxed{\displaystyle
 \sum_{0< |r|\le B} w_r \frac{R_w(v+qr)}n
 =\frac{M(v)}n+O_\eta(H^{-2}).}\qquad (1)
```

这里 $`q=1`$，或 $`q`$ 的全部素因子至少为 $`H^3`$ 且 $`qB\le n/H^8`$。无需排除整除某个移位的步长。公式允许删掉中心，因而右侧即使在一个例外点也可由其他位置的配对恢复。它没有估计 $`R_w(v)`$ 自身。

## 1. 先在真实配对里取子数列

允许任意正整数 $`q`$ 满足 $`qB\le n/H^8`$。对 $`D\ge1`$ 记

```math
 a_p(v)=\frac{c_p(v)}{(p-1)^2},\qquad
 \mathfrak S_D(v)=\prod_{p\mid D}(1+a_p(v)).
```

对每个 $`1\le l\le Q`$ 有

```math
 \sum_{l\mid r}\eta(r/B)\frac{R_w(v+qr)}n
 =\frac B l\mathfrak S_{ql}(v)
 +O_\eta\left(H^2+\frac B l H^{-6}\right).\qquad (2)
```

先把分母换为 $`m=v+qr`$，素数放宽到全部有序素数对。每次至多多出 $`O(n^{1/3}+\sqrt n+qB)`$ 对，单对权至多 $`O(H^2)`$，换分母也只损失 $`O(H^{-6})`$。在 $`m\equiv v\bmod ql`$ 上用 [134 式 (4)](134-mod-pair.md) 的光滑估计，取 $`X=n`$，窗宽 $`qB`$，中心 $`v`$，可把支撑平移缩放到该式的形式。此处 $`m/n`$ 在 1 附近，$`q l\le n`$，$`B/l\gg H^6`$。若 $`ql`$ 为奇数，偶项改用模数 $`2ql`$，主因子加倍，项数参数减半。奇和数仅可能含素数 2，其贡献在误差内。这样得到 (2)。

## 2. 把同一个素数的两种选择相减

用 $`c_d(r)=\sum_{l\mid d,\,l\mid r} l\mu(d/l)`$。此式由在全部模 $`d`$ 的加性相位中对分子互素条件容斥即得。对平方自由 $`d`$，代入 (2) 后的系数恰为

```math
 \sum_{l\mid d}\mu(d/l)\mathfrak S_{ql}(v)
 =\mathfrak S_q(v)\prod_{p\mid d}
 \big((1+\mathbf1_{p\nmid q}a_p(v))-1\big)
 =\mathfrak S_q(v)\mathbf1_{(d,q)=1}\frac{c_d(v)}{\varphi(d)^2}.
```

总误差用 $`\sum_{d\le Q}\sum_{l\mid d}l=\sum_{l\le Q}l\lfloor Q/l\rfloor\le Q^2`$。事实上 (2) 中 $`BH^{-6}=H^2`$。去掉 $`r=0`$ 也只花费 $`O(H^2Q^2/B)`$，由 $`c_d(0)=\varphi(d)`$ 和平凡配对界得到。因此对任意 $`|t_d|\le1`$，将权中的 $`T_0(Q/d)`$ 换成 $`t_d`$ 后，(1) 左侧等于

```math
 \mathfrak S_q(v)\sum_{\substack{d\le Q\\(d,q)=1}}
 \frac{\mu^2(d)c_d(v)}{\varphi(d)^2}t_d
 +O_\eta(H^2Q^2/B).\qquad (3)
```

这里直接用了带符号的子数列和，完全避开了[较长步长的恢复公式](096-step-recovery.md)中必须另行估计的大除数尾。

对 (1) 的步长，$`q`$ 与全部 $`d\le Q`$ 互素，且 $`\mathfrak S_q(v)=1+O(1/(H^2\log H))`$，因为它至多含 $`H/(3\log H)`$ 个不同素因子。其余和的绝对值用 $`\sum_{d\le Q}\mu^2(d)/\varphi(d)\ll\log(2Q)`$。由 [129 第 2 节](129-arc-peak.md) 所用的主弧展开，取原权就得到 (1)。

## 3. 任意步长的修正

任意 $`q`$ 可以用依赖 $`v`$ 的权。当 $`(d,q)=1`$ 时取

```math
 t_d=\frac1{\mathfrak S_q(v)}
 \sum_{b\mid\prod_{p\mid q}p}
 \frac{c_b(v)}{\varphi(b)^2}T_0(Q/(db)).
```

其余 $`d`$ 置零。系数一致有界，因为分子取绝对值后除以分母，至多留下 $`\prod_{p>2}(1+(p-1)^{-2})/(1-(p-1)^{-2})`$，2 处用 $`v`$ 偶。故 (3) 仍适用。每个平方自由分母唯一拆成 $`db`$，代入后恰恢复主弧。特别地，$`q`$ 为正次二幂时，只需奇数 $`d`$，系数为 $`(T_0(Q/d)+T_0(Q/(2d)))/2`$，与 $`v`$ 无关。

## 4. 单步与核验范围

令 $`\mathcal D F(x)=F(x)-(2L_n)^{-1}\sum_{j=1}^{L_n}(F(x+2^j)+F(x-2^j))`$，这里 $`L_n`$ 在全部位置固定。对 (1) 的步长，由 001 的截平误差有

```math
 J(n)/n=\mathcal D R_w(n)/n-
 \sum_{0< |r|\le B}w_r\mathcal D R_w(n+qr)/n+O_\eta(1/H).
```

这给出了同一组近邻权。要原样传递题面的常数仍须控制误差或留有余量。下一步保留 $`r=0`$，检验差核的正性及两种反射能量的方向。

[ShortProject.lean](../lean/ShortProject.lean) 在 [009](009-marks.md) 的环境严格通过。BOC.ShortProject.sieve、shared 核验逐素数容斥及共因子消失，signed 核验带符号有限和的误差，divisorBudget、evenStep、budget 核验除数代价、二幂步长系数及最后的幂次。仅用标准三公理。GRH 下的分析与原题归约仍是纸面推导。原题未证。
