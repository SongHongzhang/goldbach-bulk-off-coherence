# 134 · 在任意偶数等差数列上平均真实配对

2026-12-14 · [题面](../README.md) · [主弧比较](004-truncation.md) · [特征估计](095-half-arc.md) · [Lean](../lean/ModPair.lean)

假设 Dirichlet GRH。令 $`H=\log X,\ h=\log H`$。对所有充分大的 $`X`$，在 $`(X,2X]`$ 内任取一段含 $`B`$ 项的全偶等差数列，公差不限。存在绝对常数 $`C,c>0`$，只要 $`B\ge C H^2`$，其中至少 $`cB/h`$ 项满足题面下界 $`J(n)/n\ge-1/1152`$。

对含许多小素因子的模数还可提高这个比例。设 $`W=\prod_{p\le y}p`$，$`c_0 H\le y\le 2H`$，$`c_0>0`$ 固定。在 $`(X,2X]`$ 中全部 $`W`$ 的倍数上取算术平均。若 $`N=X/W`$ 满足 $`Nh/H^2\to\infty`$，则

```math
 \begin{aligned}
 \mathbb E\,R_w(n)/n&=W/\varphi(W)+o(h),\\[3pt]
 \mathbb E\,AR_w/n&=2C_2+o(h),\\[3pt]
 \mathbb E\,J(n)/n&=(e^\gamma-3+2\log 2)h+o(h).
 \end{aligned}\qquad (1)
```

当 $`N\ge H^2 h^2\log h`$ 时前两行误差均可写成 $`O(h^{-2})`$。在原来的 $`Nh/H^2\to\infty`$ 条件下，该族中 $`J(n)\ge0`$ 的比例下极限至少为

```math
 \frac{e^\gamma-3+2\log 2}{4e^\gamma-3+2\log 2}>0.030 .
```

这里始终使用 [001](001-multiples-of-six.md) 的题面素数范围及移位平均。以下纸面论证不用全区间上的哥德巴赫均方定理。

## 1. 光滑素数和的两个界

取非负光滑函数 $`g`$，在 $`[0,3]`$ 恒为 1，在 $`[4,\infty)`$ 恒为零。写 $`e(x)=\exp(2\pi i x)`$。对模 $`D\le X`$ 的任意特征令

```math
 \begin{aligned}
 F(u)&=\int_0^\infty g(x)e(ux)\,dx,\\[3pt]
 E_\chi(u)&=\sum_p(\log p)g(p/X)\chi(p)e(up/X)
      -\mathbf1_{\chi=\chi_0}XF(u).
 \end{aligned}
```

对 $`1\le T\le X^2`$，一致有

```math
 \sup_{|u|\le T}|E_\chi(u)|\ll\sqrt{XT}\,H,\qquad
 \int_{-T}^T|E_\chi(u)|^2\,du\ll XT H^2 .\qquad (2)
```

这里重新说明 [095 第 2 节](095-half-arc.md) 要改动的部分。沿用该节的 [Main 零点前提](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e2cca9593b78168ebcf790f9d0c976cf1b43b1fe/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean)。换成本原特征的冯·曼戈尔特和，导子差损失 $`O(H^2)`$，高次素数幂由切比雪夫界损失 $`O(\sqrt X)`$。在 $`1+1/H`$ 上对 $`-L'/L`$ 用 Mellin 反演，移线到 $`1/10`$，截高取 $`[X^4,X^4+1]`$ 中避开零点的值。按 [091 第 2 节](091-wide-spectrum.md) 的圆盘估计，单位高度零点数和左边线上对数导数均为 $`O(H)`$，横边上为 $`O(H^3)`$。这里导子放宽到 $`X`$ 仍有 $`\log(D(X^4+2))\ll H`$。圆盘方法亦见 [Tao 讲义](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)。

把 $`g`$ 在正半轴按 $`x\asymp Z`$ 作光滑二进分解，$`Z\le4`$。换元 $`x=Zv`$ 后每块函数 $`g_Z(v)`$ 支撑在 $`[1/2,2]`$，各阶导数一致有界。$`Z<X^{-1/2}`$ 的全部块由切比雪夫界逐点合计 $`O(\sqrt X)`$。对其余块写 $`Y=XZ,\ U=1+TZ`$。极点给出相应的积分主项。零点及左边线分别用 $`\sigma=1/2,1/10`$，其核为

```math
 Y^{\sigma+it} I_{\sigma+it}(uZ),\qquad
 I_s(w)=\int g_Z(v)v^{s-1}e(wv)\,dv .
```

在 $`|t|>100U`$ 处对合相位用对数变量反复分部积分，得到 $`I_{\sigma+it}(uZ)\ll_j |t|^{-j}`$，横边及原竖线尾部也一样。故横边和原线尾部可忽略，高频零点和左边线高段逐点至多 $`O(\sqrt Y H)`$。

在 $`|t|\le100U`$ 上，零点的计数测度及左边线上对数导数绝对值乘 Lebesgue 测度，在每个单位区间的质量都为 $`O(H)`$。固定 $`w`$，由对数变量 Plancherel，$`I_{\sigma+it}(w)`$ 及其对 $`t`$ 的导数平方积分有界，故各单位区间模长上确界的平方和有界。Cauchy 给出该块逐点界 $`O(\sqrt{YU}H)`$。

若 $`TZ\ge1`$，对低段用 $`w`$ 变量的 Plancherel。两个核去掉 $`Y^{\sigma+it}`$ 后内积为

```math
 \int |g_Z(v)|^2v^{2\sigma-1+i(t-t')}\,dv\ll(1+|t-t'|)^{-2}.
```

每行对上述测度积分为 $`O(H)`$，再乘总质量 $`O(UH)`$。换回 $`du=dw/Z`$，该块平方积分至多 $`O(YUH^2/Z)=O(YTH^2)`$。若 $`TZ<1`$ 则逐点界已足够。对平方根范数按 $`Z`$ 求和，$`\sum_Z\sqrt Z\ll1`$，即得 (2)。

## 2. 用部分置换控制双误差

设 $`D`$ 为偶数，$`n\equiv a\bmod D`$，$`a,s`$ 为偶数，$`|s|\le2\sqrt X`$。令 $`t=a+s`$，在模 $`D`$ 的单位中取 $`I_t=\{r:(t-r,D)=1\}`$，写

```math
 \mathfrak S_D(t)=D|I_t|/\varphi(D)^2
 =\prod_{p\mid D}\left(1+\frac{c_p(t)}{(p-1)^2}\right)
 \le D/\varphi(D)\ll h .
```

这里 $`c_p`$ 为 Ramanujan 和，见 [041](041-progression-mean.md)。令 $`S_r(u)`$ 为 (2) 中限于 $`p\equiv r\bmod D`$ 而不乘特征的素数和。写 $`b=XF(u)/\varphi(D),\ x_r=S_r-b`$。则

```math
 \begin{aligned}
 \sum_{r\in I_t} S_r S_{t-r}
 &=|I_t|b^2+2b\sum_{r\in I_t} x_r+\sum_{r\in I_t}x_r x_{t-r},\\[3pt]
 \left|\sum_{r\in I_t}x_r x_{t-r}\right|
 &\le\sum_{r\bmod D}^{*}|x_r|^2
 =\frac1{\varphi(D)}\sum_{\chi\bmod D}|E_\chi(u)|^2 .
 \end{aligned}\qquad (3)
```

最后一步用特征正交。对第一行的线性项，不能直接按每个单位类取绝对值。对 $`(t-r,D)=1`$ 容斥，给出 $`d\mid D`$、$`r\equiv t\bmod d`$ 的条件。若 $`(t,d)>1`$ 则为空，否则用模 $`d`$ 特征展开这个指标，再拉回模 $`D`$。系数绝对值和为 1。因而

```math
 \left|\sum_{r\in I_t}x_r\right|
 \le 2^{\omega(D)}\max_{\chi\bmod D}|E_\chi(u)|,
 \qquad 2^{\omega(D)}=X^{o(1)} .
```

## 3. 还原一个短区间

取 $`[t_0,t_0+\lambda X]\subset[X,2X]`$，$`1/X\le\lambda\le1`$。以固定非负光滑函数 $`\psi`$ 为权，支撑在 $`(0,1)`$，记 $`w_n=\psi((n-t_0)/(\lambda X))`$，$`B_0=\lambda X/D\ge1`$。令 $`R(v)`$ 暂计全部有序对。则

```math
 \sum_{n\equiv a\bmod D} w_n\frac{R(n+s)}n
 =B_0\,\mathfrak S_D(t)\int\psi
 +O_\psi(H^2+B_0 X^{-1/2+o(1)}).\qquad (4)
```

确实，取 $`f(z)=\psi((z-t_0/X)/\lambda)/z`$，用傅里叶反演把 (3) 第一行乘 $`\widehat f(u)e(-us/X)/X`$ 后积分。因 $`p+p'=n+s\le3X`$，两端的 $`g`$ 恒为 1。补入有一端整除 $`D`$ 的素数，每个和数归一化损失 $`O(H^3/X)`$。主项用 $`g*g(z+s/X)=z+s/X`$，给出 (4) 所写主项及 $`O(B_0 h/\sqrt X)`$。

有 $`|\widehat f(u)|\ll_j\lambda(1+\lambda|u|)^{-j}`$。由 (2)、(3)，在 $`T/2<|u|\le T`$ 上双误差花费 $`O(\lambda T(1+\lambda T)^{-3}H^2)`$，最内层用 $`|u|\le1`$。按二进尺度求和共 $`O(H^2)`$。线性项用 $`F(u)\ll(1+|u|)^{-1}`$。对每个容斥项先按特征系数求和，用 (2) 的积分界和 Cauchy，单层花费至多

```math
 \ll \frac{\sqrt X H}{\varphi(D)}\,
       \lambda(1+\lambda T)^{-3}.
```

计入所有层及所有容斥项即 $`B_0 X^{-1/2+o(1)}`$。在 $`|u|>X^2`$ 以任意高阶衰减和平凡界收尾。以上估计对支撑稍放宽而仍在 $`z\asymp1`$、$`z+s/X<3`$ 的权同样成立。

若取长度 $`\le X`$ 的任意子区间的硬截断，以宽 $`\eta X`$ 的光滑卷积从上下夹逼，$`1/X\le\eta\le1/10`$。可先将区间两端向外或向内各移 $`\eta X`$，再卷积支撑在 $`[-\eta X,\eta X]`$ 的非负单位质量核，过短时下界取零。除以 $`z`$ 后傅里叶界为 $`O_j((1+|u|)^{-1}(1+\eta|u|)^{-j})`$，由各阶导数的积分范数得到。每一层双误差花费 $`O(H^2(1+\eta T)^{-3})`$，线性项仍可忽略。记 $`N=X/D`$。故对区间内同余项求和并除以 $`N`$，主项为区间长度除以 $`X`$ 再乘 $`\mathfrak S_D(t)`$，误差至多

```math
 O\left(h\eta+\frac{H^2\log(2/\eta)}N+X^{-1/2+o(1)}\right).\qquad (5)
```

## 4. 任意公差

与 (4) 同权的 $`\mathfrak S(n+s)`$ 之和也是 $`B_0\mathfrak S_D(t)\int\psi`$，误差为 $`O_\psi(H+B_0 h^2/H)`$。用 [004](004-truncation.md) 的展开 $`2C_2\sum_{d\mid n+s}f(d)`$，这里 $`d`$ 限奇平方自由数，$`f(d)=\prod_{p\mid d}(p-2)^{-1}`$。若 $`l=(d,D)`$ 不整除 $`t`$ 则贡献为零，否则指标在数列中每 $`d/l`$ 项出现一次，加权计数为 $`B_0(l/d)\int\psi+O_\psi(1)`$。对 $`d\le3X`$ 用 $`\sum f(d)\ll H`$。主项延至无穷的欧拉乘积逐素数正好是 $`\mathfrak S_D(t)`$。尾项用 $`\log d/\log(3X)`$ 控制，乘积归一化后的对数期望至多

```math
 \sum_{p\mid D}\frac{\log p}{p-1}
 +\sum_{p>2}\frac{\log p}{p(p-2)}\ll h .
```

第一和在 $`H`$ 处分段，大素数用 $`\sum_{p\mid D}\log p\le H`$。

给定 $`B`$ 项的数列，取其上 $`L_n`$ 不变的最长一段，长度至少 $`B/2`$。以首末两项作区间端点，则 $`B_0\asymp B`$。从全部素数对换回题面的范围，每项归一化损失 $`O(X^{-1/2}H^2)`$，因为只需删掉一端很小或大于 $`n`$ 的配对。对中心及移位分别应用 (4)，再用 004 的 $`[K_c]\le\mathfrak S(n)+o(1)`$、$`[K_s]=A\mathfrak S+o(1)`$ 和 001 的截平误差，得到

```math
 \sum w_n J(n)/n\ge -O_\psi(H^2)-o(B_0).
```

固定 $`0\le\psi\le1`$ 且 $`\int\psi>0`$。取 $`C`$ 足够大后，右边至少为 $`-\sum w_n/2304`$。又由 [003](003-energy.md) 及主弧估计，$`J(n)/n\ll h`$。对 $`J(n)/n+1/1152`$ 只保留非负项，即得开头的项数下界。尤其每个长度为充分大常数乘 $`\log^2 X`$ 的连续偶数段内都有合格点。

## 5. 小素数连乘积的倍数

取 $`D=W,\ a=0`$。中心局部因子为 $`W/\varphi(W)=e^\gamma h+O_{c_0}(1)`$，见 [132](132-ratio-edge.md)。对两边移位，局部因子同为 $`2\prod_{2<p\le y}(1-1/(p-1)^2)=2C_2+O(1/y)`$。将区间按 $`L_n`$ 切为至多两段，用 (5)。当 $`Nh/H^2\to\infty`$ 时，先固定 $`\eta`$ 再令其趋零即得前两行。当 $`N\ge H^2h^2\log h`$ 时取 $`\eta=h^{-3}`$。使用真实项数代替 $`N`$ 只改变 $`O(h/N)`$。

由 [129](129-arc-peak.md)、[130](130-peak-loss.md)，所有这些倍数都满足 $`[K_c]-[K_s]=(3-2\log 2)h+O_{c_0}(1)`$，因为缺失素数的倒数和为 $`O_{c_0}(1/h)`$。得到 (1)。最后，[011 第 3、4 节](011-square.md) 的筛权满足 $`P\le V`$，故在其区间内 $`H_n^2(P*P)(n)\le H_n^2(P*V)(n)=4n\mathfrak S(n)+o(n)`$，这里 $`H_n=\log n`$。补回至多 $`O(\sqrt n)`$ 对后，$`R_w(n)/n\le4\mathfrak S(n)+o(1)`$。又 $`\mathfrak S(n)\le e^\gamma h+O_{c_0}(1)`$，因为大于 $`y`$ 的整除素数倒数和为 $`O_{c_0}(1/h)`$。扣掉主弧差并用 $`AR_w\ge0`$，得 $`J(n)/n\le(4e^\gamma-3+2\log 2)h+O_{c_0}(1)`$。将 (1) 与此上界比较即得比例。

[133 第 2 节](133-peak-count.md) 中每个固定 $`\delta>0`$ 的显式子族都在这个范围内。这里只得子族上的比例，尚未排除稀疏例外。

## 6. 核验范围

[ModPair.lean](../lean/ModPair.lean) 用 [009](009-marks.md) 的 Lean 环境严格通过。BOC.ModPair.expand、corr 核验有限置换的双线性分解和模长界，localShift 核验移位局部因子，block、density 核验从加权和到项数与比例的两个不等式。仅用标准三公理。特征估计、平均公式和渐近推论仍在纸面层面，原题未证。
