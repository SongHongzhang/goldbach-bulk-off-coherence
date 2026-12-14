# 017 · 有符号偶数层的绝对尾界

2026-12-14 · [题面](../README.md) · [前一篇](016-paired.md) · [Lean](../lean/Absolute.lean)

[016](016-paired.md) 把素数对换成两端都有偶数个素因子的合数对，权可以取负值。本篇证明在**取绝对值后**仍有统一的尾界。这样能删去大量素因子和很小的素因子，同时保留逐偶数的误差控制。

## 1. 结论

设 $`m`$ 是充分大的偶数，$`H=\log m`$，$`h=\log H`$，$`v_d=(\log d)/H`$，$`v_*(x)`$ 是 $`x`$ 最小素因子的 $`v`$ 值，$`v_*(1)=1`$。沿用 [016](016-paired.md) 的 $`W=P+E`$，$`\omega`$ 计不同素因子。对固定参数

```math
\rho>1,\qquad \beta>0,\qquad \sqrt2\,\rho+\beta<3/2
```

有如下纸面估计，右侧常数只依赖所选参数。

```math
\boxed{\sum_{x+y=m}
 \frac{\rho^{\omega(x)+\omega(y)}|W(x)W(y)|}
 {(v_*(x)v_*(y))^\beta}\ll_{\rho,\beta}m\mathfrak S(m).}
\qquad (1)
```

例如可取 $`\rho=51/50`$、$`\beta=1/40`$。$`P,E`$ 支撑不交，所以任一端可独立换成 $`P`$ 或 $`E`$。此外只取 $`(x,y)>1`$ 的和为 $`o(m)`$。证明结合 [012](012-tails.md) 的逐级提取、[015](015-endpoint.md) 的带权二次矩和 [016 式 (4)](016-paired.md) 的两列系数估计。重要变化是在不同的频率范围内使用不同的素因子权。

## 2. 小素因子的差分

取 $`\epsilon=10^{-6}`$，$`u\ge u_0=2^{25}`$，$`u\le 2h^2`$。令 $`z=m^{1/u}`$。取一个光滑截断 $`\chi`$，在 $`[-2,2]`$ 上为 1，在 $`[-3,3]`$ 外为零，写

```math
f(t)=2t_+\chi(t),\qquad F_a(t)=\sum_{b\mid a}\mu(b) f(t-v_b),
\qquad N_a=\|F_a\|_2+H^{-1}\|F'_a\|_2 .
```

导数按几乎处处的值取，范数在实轴上。对平方自由的 $`x`$，取 $`a`$ 为所有 $`p\le z`$、$`p\mid x`$ 的乘积。则

```math
W(x)/H=\sum_{d\mid x/a}\mu(d) F_a(v_x/2-v_d).
\qquad (2)
```

因为每个 $`bd\mid x`$，所用自变量在 $`[-1,1]`$ 内。事实上 $`d>\sqrt x`$ 时整项为零。

下面固定 $`\beta<\gamma<3/2-\sqrt2\rho`$，以及常数 $`B>0`$。记

```math
L(a)=\prod_{p\mid a}(1-1/p)^{-2},\qquad
D_g(a)=\rho^{\omega(a)}v_*(ga)^{-\beta}L(a)a^{Bu/H}.
```

对任意平方自由的 $`g\le m`$，素因子均不超过 $`z`$，有

```math
\boxed{\sum_b\frac{D_g(b)}b N_{gb}
\ll_B 2^{\omega(g)}v_*(g)^{\gamma-\beta},}
\qquad (3)
```

其中 $`b`$ 取与 $`g`$ 互素且素因子均不超过 $`z`$ 的平方自由数，可以不限制大小。隐常数还依赖 $`\rho,\beta,\gamma`$。这里 $`g`$ 用来保留两端共享的素因子。

### 2.1 每个频带重新配权

取傅里叶变换的核为 $`e^{-it\xi}`$。由分部积分，$`|\widehat f(\xi)|\ll(1+|\xi|)^{-2}`$。每个 $`p\mid gb`$ 贡献因子 $`1-e^{-i\xi v_p}`$。先取 $`1\le T\le H`$，频域为 $`T\le|\xi|\le 2T`$，或在 $`T=1`$ 时包括零附近。记 $`N_{gb,T}`$ 为把定义 $`N_{gb}`$ 的两个范数按 Plancherel 限在该频带后的量。设

```math
w=\rho/\sqrt2,\qquad
w_p=w\max(1,(T v_p)^{-1}),\qquad
w_b=\prod_{p\mid b}w_p .
```

带权 Cauchy 给出

```math
\left(\sum_b D_g(b)N_{gb,T}/b\right)^2
\le\left(\sum_b\frac{D_g(b)^2}{b w_b}\right)
    \left(\sum_b\frac{w_b}{b}N_{gb,T}^2\right).
```

第一因子至多为常数乘 $`T^{\rho^2/w}(T^{2\beta}+v_*(g)^{-2\beta})`$。先不计 $`v_*(gb)^{-2\beta}`$，对数欧拉乘积上界为

```math
\frac{\rho^2}{w}\sum_{p\le z}\frac{\min(1,Tv_p)}p+O_B(1)
\le \frac{\rho^2}{w}\log T+O_B(1).
```

确实 $`p^{2Bu/H}-1\ll_B u v_p`$，$`u\sum_{p\le z}v_p/p\ll1`$，而 $`L(p)^2-1\ll1/p`$。在 $`v_p\le1/T`$ 用阶乘估计或 Chebyshev，其余用 Mertens。再用 $`v_*(gb)^{-2\beta}\le v_*(g)^{-2\beta}+\sum_{p\mid b}v_p^{-2\beta}`$ 标记一个素数，额外因子至多为

```math
v_*(g)^{-2\beta}+O_B\left(\sum_{p\le z}
  \frac{\min(1,Tv_p)}{p v_p^{2\beta}}\right)\ll_B v_*(g)^{-2\beta}+T^{2\beta}.
```

最后一步在 $`1/T`$ 两侧按 $`v_p`$ 二进分组，每组素数倒数和有界，且 $`0<2\beta<1`$。

### 2.2 第二因子与高频

对 $`g`$ 取最小素因子单独估计，得

```math
\prod_{p\mid g}|1-e^{-i\xi v_p}|
 \ll 2^{\omega(g)}\min(1,T v_*(g))^\gamma.
```

当 $`g=1`$ 也成立。第二因子中对 $`b`$ 求和给出的欧拉乘积至多为

```math
\prod_{p\le z}\left(1+\frac{w_p|1-e^{-i\xi v_p}|^2}p\right)
\ll (\log z)^{2w}
 \left|\zeta\left(1+\frac1{\log z}+\frac{i\xi}H\right)\right|^{-2w}
\ll T^{2w}.
```

首个不等式同 [015 第 4 节](015-endpoint.md)。将 $`w_p`$ 降至 $`w`$ 的对数代价为 $`O(T\sum_{v_p\le1/T}v_p/p)=O(1)`$。末步在零附近用单极点，远离零的有界频率 $`\xi/H`$ 可由 015 第 5 节的莫比乌斯部分和积分直接控制倒数，且 $`(\log z)/H\le1`$。于是第二因子至多为常数乘

```math
4^{\omega(g)}\min(1,T v_*(g))^{2\gamma} T^{2w-3}.
```

这里 $`T^{-3}`$ 来自频带长度与 $`|\widehat f|^2`$，导数项的额外乘子 $`|\xi|/H`$ 有界。

对 $`|\xi|>H`$ 整段取 $`T=H`$ 的权，$`g`$ 的因子用 $`2^{\omega(g)}`$，因 $`H v_*(g)\ge\log2`$ 可保留上式的形式。此时 $`w_p>w`$ 只可能在 2 处。欧拉乘积保留倒数的幂，不用逐点界。以 $`s=\xi/H`$ 换元，积分至多为常数乘

```math
H^{2w-3}\int_{|s|>1}
\frac{1+|\zeta(1+1/\log z+is)|^{-2}}{1+s^2}\,ds
\ll H^{2w-3}.
```

这用了 $`0<w<1`$ 和 015 的加权积分。取平方根后，每段只需加总

```math
2^{\omega(g)}v_*(g)^{\gamma-\beta}
 T^{\rho^2/(2w)+w+\gamma-3/2}.
```

确实，若 $`T v_*(g)\le1`$，用 $`v_*(g)^{-\beta}\ge T^\beta`$，反之用相反的不等式。这一步避免把最小因子损失计算两次。因 $`\rho^2/(2w)+w=\sqrt2\rho`$，指数严格为负，二进加总即得 (3)。

## 3. 提取和粗除数求和

由固定阶除数矩，可只考虑 $`x,y\ge m^{0.8}`$ 且平方自由。更精确地，(1) 中的权在每端至多 $`O(H^{1+\beta}\tau(x)^2)`$，因此总数 $`O(m e^{-c h^2})`$ 的例外对任意固定 $`c>0`$ 都只贡献 $`o(m)`$。下文允许删掉这样的例外。

在 $`u_0,2u_0,4u_0,\ldots`$ 中取最小的 $`u`$，使 $`x,y`$ 两端不超过 $`z=m^{1/u}`$ 的素因子乘积 $`a,c`$ 满足 $`ac\le m^\epsilon`$。可限于 $`u\le2h^2`$。事实上在 $`h^2\le u\le 2h^2`$ 的最后一个二进尺度，若仍失败，有一端的这部分超过 $`m^{\epsilon/2}`$。按 [015 第 2 节](015-endpoint.md) 的 Rankin 估计，例外数目为 $`O(m e^{-\epsilon h^2/2} H^{O(1)})`$。另可排除两端共享超过 $`m^{1/(2h^2)}`$ 的素因子，因为这样的素因子整除 $`m`$，其倒数和至多为 $`O(H e^{-H/(2h^2)})`$。

若 $`u>u_0`$，上一步失败，可从 $`(z,z^2]`$ 另取两端因子 $`a',c'`$，直到 $`aa'cc'`$ 刚超过 $`m^\epsilon`$。若 $`u=u_0`$，取 $`a'=c'=1`$。置 $`l=aa'`$、$`k=cc'`$、$`g=(a,c)`$，有

```math
lk\le m^{2\epsilon},\qquad (l,k)=g,\qquad g\mid m,\qquad
u>u_0\ \Longrightarrow\ lk>m^\epsilon .
```

固定这些因子。为控制 (2) 中的自变量，将 $`\log x,\log y`$ 切成长度至多 1 的格，格对在 $`x+y=m`$ 上给出一个区间 $`I`$，各长度之和至多 $`m`$。对第一端的粗除数写 $`d=d_1 d_0`$，$`d_1\mid a'`$，$`(d_0,a')=1`$。剩余 $`d_0`$ 是粗数，即素因子都超过 $`z`$。因已排除大的共同素因子，可以要求 $`(d_0,m)=1`$。对第二端作相同分解，记粗除数为 $`e=e_1 e_0`$。实际的整除条件蕴含 $`l d_0\mid x`$、$`k e_0\mid y`$。

对固定 $`d_1`$，令 $`A(d_0)`$ 为 $`|F_a(v_x/2-v_{d_1d_0})|`$ 在本格上的上确界。则

```math
\sum_{\substack{d_0\le\sqrt m\\d_0\ {\rm rough}}}\frac{A(d_0)}{d_0}
\ll u N_a+\mathbf1_{a=1}+
 \mathbf1_{\omega(a)=1}v_*(a).
\qquad (4)
```

先看 $`d_0=1`$。因 $`v_x\ge0.8`$，$`v_{d_1a}\le2\epsilon`$，所有平移都在斜坡的线性段。两次或更多差分为零，一次差分为 $`2v_*(a)`$，空集情形有界。

其余 $`d_0>z`$。把 $`\log d_0`$ 也按单位长度分段，每段粗数的倒数和 $`\ll1/\log z`$，这是用 [003 第 2 节](003-energy.md) 的大筛法，只筛到 $`z^{1/16}`$，分母上限取 $`\sqrt z`$。把每段的自变量范围扩成长度 $`2/H`$ 的区间，重叠次数有界。在每段上用函数绝对值的平均加上导数绝对值的积分控制上确界。这些区间都在一个有界区间内，因此上确界之和 $`\ll H\|F_a\|_2+\|F'_a\|_2`$，得到 (4)。记 (4) 的右侧为 $`M_a`$。

将 (3) 中的 $`N_{gb}`$ 换成 $`M_{gb}`$，有

```math
\sum_b D_g(b)M_{gb}/b\ll_B u\,2^{\omega(g)}v_*(g)^{\gamma-\beta}.
\qquad (5)
```

额外两项只需检查 $`gb=1`$ 或素数。若 $`g=1`$，用 $`\sum_{p\le z}v_p^{1-\beta}/p\ll1`$；若 $`g`$ 为素数，则只可能 $`b=1`$，用 $`v_*(g)^{1-\beta}\le v_*(g)^{\gamma-\beta}`$。

## 4. 只展开一个联合上筛

继续固定 $`u,a,c,a',c',d_1,e_1,I`$。第二端上确界记为 $`C(e_0)`$。以下说明，加入两端小素数排除条件后，带非负权 $`A(d_0)C(e_0)`$ 的计数主项上界为

```math
\ll \frac{|I|g}{lk}
\frac{u^2\mathfrak S(m)}{H^2}\,
L(lk)M_a M_c .
\qquad (6)
```

对 $`p\le z`$、$`p\nmid lk`$，实际对必须避开 $`x\equiv0,m\bmod p`$。记坏类数为 $`\nu_p`$，重合只算一次。令

```math
\psi_p=\frac{\nu_p-p\mathbf1_{\rm bad}}{p-\nu_p},
\qquad
G=\sum_{j\le R}\prod_{p\mid j}\frac{\nu_p}{p-\nu_p},
\qquad R=m^\epsilon.
```

这里和以下的 $`j`$ 都是由所筛素数组成的平方自由数，含 1。在通过筛的点上，

```math
\left(\frac1G\sum_{j\le R}\prod_{p\mid j}\psi_p\right)^2=1 .
```

其余点上非负。在独立均匀的局部剩余类中，括号内各项正交，平方的均值恰为 $`1/G`$。去掉 $`j\le R`$ 后按权归一化，$`\log j`$ 的期望至多 $`4\log z<(\log R)/2`$。故

```math
1/G\ll\prod_{\substack{p\le z\\p\nmid lk}}(1-\nu_p/p)
\ll \mathfrak S(m)L(lk)/(\log z)^2.
```

末步在 $`p>2`$、$`p\nmid m`$ 处用 $`1-2/p\le(1-1/p)^2`$，在 $`p\mid m`$ 处的修正乘积由 $`\mathfrak S(m)`$ 控制。在跳过的素数处用 $`L(lk)`$。

为何能用这个独立均值？将筛平方完整展开，每个局部因子按常数、$`p\mid x`$、$`p\mid y`$ 展开，重合只取一类。对每项，两端分别形成模数 $`l d_0 s`$ 和 $`k e_0 t`$，$`s,t`$ 互素且 $`st\le R^2`$，均与两端原模数互素。对 $`d_0,e_0`$ 的系数分别是 $`A(d_0),C(e_0)`$，连同各自的一元限制，仍是两列。每列绝对值为 $`m^{o(1)}`$，因为 $`A\ll\tau(a)`$，$`C\ll\tau(c)`$。可除以各自上界应用 [016 式 (4)](016-paired.md)，两模数均至多为 $`m^{1/2+4\epsilon}`$。

基础模数若相容，最大公因子必为 $`g`$。确实 $`d_0,e_0`$ 与 $`m`$ 互素，额外公共素因子不可能整除 $`m`$。相容时原密度为 $`g/(lk d_0e_0)`$，每个新增局部条件独立地乘上 $`1/p`$。不相容时所有项密度为零。故合回主项恰乘上 $`1/G`$。再放宽粗除数求和，用 (4) 两次，得到 (6)。

核对误差。四个提取因子各不超过 $`m^{2\epsilon}`$，其取值组合至多 $`m^{8\epsilon}`$，两个筛指标又至多 $`m^{2\epsilon}`$ 种。其余格数、二进尺度、$`d_1,e_1`$ 的选择和每对筛指标展开的项数及绝对系数皆为 $`m^{o(1)}`$。例如局部展开系数绝对和至多为某绝对常数的 $`\omega(j)`$ 次幂，且 $`G\ge1`$。包括 (1) 的附加权和 $`H^2`$ 也只损失 $`m^{o(1)}`$。所以总误差为

```math
O(m^{1-1/10000+10\epsilon+o(1)})=o(m).
```

## 5. 公共因子与尺度求和

由 (2) 先对粗除数取绝对值，再用 (6)。每端未提取的大于 $`z`$ 的素因子个数至多为 $`u`$，且 $`v_*(x)^{-\beta}\le u^\beta v_*(a)^{-\beta}`$，第二端同理。对 $`d_1,e_1`$ 求和至多再花 $`2^{2u}`$。合并各格的长度、恢复 $`H^2`$ 后，在 $`m\mathfrak S(m)`$ 之外只需控制

```math
\sum_u u^{2+2\beta}(2\rho)^{2u}
 \sum_{a,c,a',c'}\frac{g L(lk)}{lk}
 \frac{\rho^{\omega(a)+\omega(c)}M_a M_c}
 {(v_*(a)v_*(c))^\beta}.
\qquad (7)
```

取 $`B=8/\epsilon`$。因 $`lk>m^\epsilon`$ 在 $`u>u_0`$ 时成立，插入 $`e^{-8u}(lk)^{Bu/H}`$ 只会增大这些项，首个尺度另补一个固定常数即可。新提取的 $`a',c'`$ 各可放开到 $`(z,z^2]`$ 素数的全部平方自由乘积，费用均为

```math
\prod_{z< p\le z^2}(1+L(p)p^{Bu/H}/p)\ll_B1.
```

这里 $`p^{Bu/H}\le e^{2B}`$，该段素数倒数和有界。

再写 $`a=gb`$、$`c=gf`$。保留 $`(b,g)=(f,g)=1`$，可放弃 $`(b,f)=1`$，因为到这里上界已经是非负的。利用 $`L(lk)\le L(a)L(c)L(a')L(c')`$，对两个独立和各用 (5)。内和加上所插入的因子后至多为常数乘

```math
e^{-8u}u^2\!
 \sum_{\substack{g\mid m\\g\ {\rm squarefree}\\p\mid g\Rightarrow p\le z}}
 \frac{C_B^{\omega(g)}}g v_*(g)^{2(\gamma-\beta)}.
```

这是因为 $`p^{2Bu/H}\le e^{2B}`$ 对 $`p\mid g`$ 成立。最后这个除数和为 $`1+o(1/\log H)`$，一致于 $`u`$。的确，去掉 $`v_*`$ 因子，总和至多为 $`\prod_{p\mid m}(1+C_B/p)\ll_B h^{O_B(1)}`$，可在 $`p=H`$ 分开估计。若 $`g>1`$ 有素因子 $`\le\exp(\sqrt H)`$，还会多出 $`H^{-(\gamma-\beta)}`$。若全部素因子更大，则其非空子集总贡献 $`\ll_B H e^{-\sqrt H}`$。

因 $`e^{-8}(2\rho)^2<1`$，(7) 收敛有界，得 (1)。限制到 $`(x,y)>1`$ 时，除已删例外外必有 $`g>1`$，再用 $`\mathfrak S(m)\ll h`$ 得到 $`o(m)`$。以上常数很大，只用于证明存在统一的截断。

## 6. 一个逐偶数的计数推论

固定 $`0<\lambda<1`$ 和正整数 $`J`$。将每端限制到 $`\omega\le J`$、$`v_*\ge\lambda`$。由 (1)，对 $`E*E`$、$`P*E`$ 等任一配对，删除部分的绝对贡献至多为

```math
O_{\rho,\beta}\big(m\mathfrak S(m)(\rho^{-J}+\lambda^\beta)\big).
```

此外，由 [016 式 (2)、(3)](016-paired.md)，

```math
(E*W)(m)=(E*E)(m)+(E*P)(m)
=2m\mathfrak S(m)+O(mH^{-0.08}).
```

于是存在固定 $`J,\lambda`$，使所有充分大偶数 $`m`$ 上，保留的互素配对的这部分带符号和至少为 $`m\mathfrak S(m)`$。只留乘积为正的项仍满足此下界。每项至多为 $`4^J H^2`$，所以至少有

```math
\frac{m\mathfrak S(m)}{4^J H^2}
```

个互素有序对 $`x+y=m`$，两端平方自由，素因子均不小于 $`m^\lambda`$，各至多 $`J`$ 个。第一端为偶数个素因子的合数，第二端是素数或偶数个素因子的合数，且 $`E(x)W(y)>0`$。

要从这里单独提取 $`E*E`$ 的下界，还须限制其中由 $`E*P`$ 承担的比例。原题的中心与移位比较仍未证明。

## 7. 核验范围

[Absolute.lean](../lean/Absolute.lean) 引用 [Cube.lean](../lean/Cube.lean)，Lean 4.36.0、同 009 的 Mathlib 下严格通过，仅标准三公理。在已有相同 Mathlib 环境的项目根目录中，可将这两个文件放在同一根目录后运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Cube.olean Cube.lean
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Absolute.lean
```

需确保模块搜索路径包含该目录。

| 定理 | 核验内容 |
| --- | --- |
| BOC.Absolute.pass | 筛中所有局部检验通过时归一化平方等于 1 |
| BOC.Absolute.average | 独立局部模型中整个截断平方的精确均值 |
| BOC.Absolute.shift | 正部在平移下的差分上界 |
| BOC.Absolute.margin | 示例参数及公共因子的备用指数 $`1/25`$ |

频率估计、提取步骤、双列分布、尾界及计数推论仍为纸面证明。
