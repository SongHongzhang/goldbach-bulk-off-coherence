# 003 · 将逐素数对数权换成统一权重的代价

2026-12-14 · [题面](../README.md) · [反例模型](002-pair-model.md) · [Lean 代数部分](../lean/Energy.lean)

**纸面估计。** 令 $`H=\log n`$，$`h=1+\log H`$，$`w_p=\log p`$，$`a_p=H`$，两种权都只放在原题的 $`P_n`$ 上。沿用 [001](001-multiples-of-six.md) 中的主弧、全圆、移位平均和 $`J`$ 记号。对所有充分大的偶数 $`n`$ 一致有

```math
|J_w-J_a|\ll n\sqrt{h/H}=o(n).
```

等价地，若用素数指示函数计算原题的积分实部，再乘 $`\log^2 n`$，只需支付这个误差。因此对新量证明带有任意**固定正余量**的下界 $`(-1/1152+\eta)n`$ 就足够。无余量的临界常数暂时不能直接转移。

## 1. 互补改权的能量代价

记 $`\mathcal E(b)=\sum_k b_k^2`$。对 [002](002-pair-model.md) 的每一组互补位置，权重之和不变。对两端的和平方并按无序对求和，得到精确恒等式

```math
\mathcal E(b)-\mathcal E(w)=R_w(n)-R_b(n).
```

该模型中 $`R_b(n)\le4H^2`$。如果原题成立，则由 [001](001-multiples-of-six.md)，在足够大的 6 的倍数上，模型至少多花 $`n/4-4H^2`$ 的能量。这个数量级在 $`O(nH)`$ 的总能量界里可能看不见。

对任意只在 $`P_n`$ 上取值的实权 $`b`$，令 $`V(b)=\sum_{p\in P_n}(b_p-H)^2`$。若 $`\sum b_p=\sum w_p`$，则

```math
V(b)=V(w)+\mathcal E(b)-\mathcal E(w).
```

并且 $`V(w)\ll n/H`$。按 $`n/2^{j+1}<p\le n/2^j`$ 分块，每个非空块中 $`\log(n/2^j)\ge H/3`$。切比雪夫上界给出该块贡献 $`O((j+1)^2 n/(2^j H))`$，求和即得。对 $`a`$ 则有 $`V(a)=0`$。

**推论。** 下述估计还表明，同支撑范围、同总质量且 $`\mathcal E(b)\le\mathcal E(w)+o(n/h)`$ 的任何实权都满足 $`J_b=J_w+o(n)`$。这里不需要另外假设前缀和精度。

## 2. 全圆只看能配对的位置

令 $`N(m)`$ 计满足 $`p+q=m`$ 的有序对，$`p,q\in P_n`$。对 $`|m-n|\le\sqrt n`$ 有

```math
N(m)\ll nh/H^2.
```

下面给出大筛论证，以说明一致性。奇 $`m`$ 情况为空。取 $`z=\lfloor n^{1/16}\rfloor`$，令 $`X`$ 为所有合格的第一坐标，$`F(t)=\sum_{k\in X}e(kt)`$。每个素数 $`\ell\le z`$ 禁止 $`0,m`$ 两个剩余类，重合时只算一个，记其数为 $`\nu_\ell`$。因为素数截断在 $`n^{1/3}`$，这里没有被筛素数自身带来的例外。

对平方自由的 $`d\le\sqrt n`$，只允许 $`\ell\le z`$ 的素因子。记被禁止的剩余类集合为 $`\mathrm{bad}`$。局部函数 $`1-(\ell/\nu_\ell)\mathbf{1}_{\mathrm{bad}}`$ 在 $`X`$ 上为 1，均值为 0，归一化平方均值为 $`(\ell-\nu_\ell)/\nu_\ell`$。取积后用 CRT 和有限 Parseval，傅里叶支撑仅在既约频率，Cauchy 给出

```math
\sum_{a\bmod d,\ (a,d)=1}|F(a/d)|^2
\ge |X|^2\prod_{\ell\mid d}\frac{\nu_\ell}{\ell-\nu_\ell}.
```

对 $`d=1`$ 取零频。所有这些频率在圆上至少间隔 $`1/n`$。由[加法大筛，Davenport–Halberstam 不等式](https://www.renyi.hu/~gharcos/large_sieve.pdf#page=1)，左侧总和为 $`O(n|X|)`$。

右侧的除数权在去掉大小限制后总和为 $`G=\prod_{\ell\le z}(1-\nu_\ell/\ell)^{-1}`$。以此归一化，$`\log d`$ 的期望至多为 $`2\sum_{\ell\le z}\log\ell/\ell\le4\log z`$，后一个界由 $`\lfloor z/\ell\rfloor\ge z/(2\ell)`$ 和 $`z!`$ 的素因数分解得出。所以至少一半权重落在 $`d\le\sqrt n`$。此外

```math
G\ge\left(\prod_{\ell\le z}(1-1/\ell)^{-1}\right)^2
\prod_{\ell\mid m}(1-1/\ell)\gg H^2/h.
```

首个乘积展开后包含到 $`z`$ 为止的调和和。末项的倒数对 $`\ell>H`$ 的部分有界，因为不同因子数为 $`O(H)`$。对 $`\ell\le H`$，与 $`\zeta(1+1/\log H)`$ 的部分欧拉乘积比较。对数之差的高次幂项绝对有界，一次项至多为 $`\sum_{\ell\le H}(\log\ell)/(\ell\log H)=O(1)`$，由同一个阶乘估计得到。再用 $`\zeta(1+t)\le 1+1/t`$ 即得。以上证明了所需对数节省。

在合格的 $`N(m)`$ 个有序对上展开 $`b_p=H+(b_p-H)`$。两列坐标各不重复，故由 Cauchy 得

```math
|R_b(m)-H^2 N(m)|\le 2H\sqrt{N(m)V(b)}+V(b)
\ll\sqrt{nhV(b)}+V(b).
```

## 3. 主弧只用局部能量

直接对全圆用 Cauchy，误差规模是 $`\sqrt{(nH)(n/H)}=n`$。改在主弧上计算。由 [001 第 2 节](001-multiples-of-six.md) 的一致主弧近似及单弧平方积分，

```math
\int_{\mathfrak M_n}|S_w|^2\ll n\sum_{q\le Q_n}\frac{\mu^2(q)}{\varphi(q)}+o(n)\ll nh.
```

末步将 $`q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)`$ 展开，利用 $`\sum_d \mu^2(d)/(d\varphi(d))<\infty`$。注意 $`\log Q_n=O(h)`$。由全圆 Parseval，$`S_a-S_w`$ 的平方积分为 $`V(w)`$，所以 $`S_a`$ 在主弧上也有 $`O(nh)`$ 的能量。由平方差分解，对所有 $`m`$ 一致有

```math
|M_b(m)-M_a(m)|\le 2\sqrt{V(b)\int_{\mathfrak M_n}|S_a|^2}+V(b).
```

## 4. 代回冻结的正部权重

用 $`V(b)\le n`$ 时的粗界 $`\mathcal E(b)\le 2V(b)+2H^2|P_n|\ll nH`$，两种权的截断各花 $`O(n/H)`$。对原频率和移位平均分别合并前两节，得到

```math
|J_b-J_a|\ll\sqrt{nhV(b)}+V(b)+n/H.
```

取 $`b=w`$ 证明开头的估计。若 $`b`$ 满足第 1 节推论的两个条件，则 $`V(b)=o(n/h)`$，先与 $`a`$ 比较，再用三角不等式即得推论。

**剩余目标。** $`H^2(N(n)-AN)`$ 还要与 $`M_w(n)-AM_w`$ 作带符号比较。改权已经把素数对的内部权重消去，未提供逐个偶数的下界。下一步要检查移位主弧是否可以一致换成只依赖有限个同余类的函数，中心项仍保留原本的截尾。

## 核验范围

[Energy.lean](../lean/Energy.lean) 中 BOC.reflection 验证成对守恒式，BOC.centered 验证等质量下的能量换算，BOC.onPairs 对任意有限集合上两列数据验证第 2 节最后的 Cauchy 界。严格检查环境同 001。大筛、主弧估计和渐近合成是纸面推导。
