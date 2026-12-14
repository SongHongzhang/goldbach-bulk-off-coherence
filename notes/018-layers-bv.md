# 018 · 留下一个自由素因子的逐偶数配对

2026-12-14 · [题面](../README.md) · [前一篇](017-absolute.md) · [Lean](../lean/LayersBV.lean)

设 $`m`$ 是充分大的偶数，$`H=\log m`$，$`h=\log H`$。固定 $`0<\lambda<1/2`$。以下都是纸面结果，常数可依赖 $`\lambda`$。定义 $`W_j(1)=0`$，并对 $`y>1`$ 定义

```math
W_j(y)=\frac{\mu^2(y)}{(\log y)^{j-1}}
 \sum_{d\mid y}\mu(d)(\log y-2\log d)_+^j,\qquad j=1,2 .
```

$`W_1`$ 即 [016](016-paired.md) 中的 $`W`$。$`\mathfrak S(m)`$ 是 [013](013-layers.md) 中的完整奇异级数。

## 1. 每个余因子各自取绝对值

取任意整数集合 $`\mathcal C\subset[m^\lambda,m]`$，元素的每个素因子都至少为 $`m^\lambda`$。令 $`p`$ 跑过区间 $`J\subset[m^\lambda,m]`$ 内的素数，另要求 $`cp\in I`$，其中 $`I\subset(0,m)`$ 也是任意区间。记这样的素数集合为 $`\mathcal P_c`$。则

```math
\boxed{
 H\sum_{c\in\mathcal C}
 \left|\sum_{p\in\mathcal P_c}
       \big(W_j(m-cp)-2j\mathfrak S(m)\big)\right|
 \ll_\lambda m H^{-0.08}.}
\qquad (1)
```

选定 $`k\ge2`$ 个互不重叠的素因子区间，每个区间取一个素数相乘，令 $`U_B`$ 是所得乘积在 $`I`$ 中的指示函数乘 $`H`$。先取前 $`k-1`$ 个的乘积为 $`c`$，最后一个区间作 $`J`$。唯一分解和 (1) 给出

```math
(U_B*W_j)(m)=2j\mathfrak S(m)\sum_x U_B(x)+O_\lambda(m H^{-0.08}).
\qquad (2)
```

(1) 还允许看过误差后再挑选任意一批 $`c`$。例如令 $`Z=W_2-W_1`$。若 $`\sum_c\#\mathcal P_c\gg m/H`$，则除去按 $`\#\mathcal P_c`$ 加权的 $`O_\lambda(H^{-0.08})`$ 比例（常数也可依赖质量下界），每个剩下的非空组都有

```math
\sum_{p\in\mathcal P_c}Z(m-cp)\ge\mathfrak S(m)\#\mathcal P_c .
\qquad (3)
```

因为坏组在两式作差后每单位质量至少损失 $`\mathfrak S(m)\gg1`$。而 $`Z`$ 在素数、1 和非平方自由数上全为零。这给出各组中带正权的合数伙伴，仍未限定伙伴有几个素因子。

## 2. 只需一个素数变量满足小导子消去

给每个 $`c`$ 任意实权 $`|a_c|\le1`$，置

```math
U(x)=H\sum_{\substack{c\in\mathcal C,\ p\in J\ {\rm prime}\\cp=x}} a_c .
```

每个 $`x<m`$ 最多出现 $`1/\lambda`$ 次。对任意 $`A,C>0`$，可取足够大的 $`B`$，使任意区间 $`I'\subset(0,m)`$ 上有

```math
\sum_{q\le\sqrt m/H^B}\tau(q)^C
\left|\sum_{\substack{x\in I'\\x\equiv m\bmod q}}U(x)
-\frac{\mathbf1_{(q,m)=1}}{\varphi(q)}\sum_{x\in I'}U(x)\right|
\ll_{A,C,\lambda}mH^{-A}.
\qquad (4)
```

这是对每个共同区间的一致估计。以下应用不需要把区间上确界放在模数和的里面。

先按 [013 第 5 节](013-layers.md) 在单位类去主特征，暂不加除数权。以公比 $`1+H^{-K}`$ 分割 $`c,p`$，共 $`O(H^{2K+2})`$ 个盒。与乘积边界相交的盒在整数轴上总共只占端点附近两段，长度 $`O(mH^{-K})`$，按重数上界计，连 $`H`$ 的代价为 $`O_\lambda(mH^{2-K}+\sqrt m H)`$。先让 $`K`$ 大于所需精度加 4。

每个完整盒的两个尺度 $`R,S\ge m^\lambda`$，$`RS\ll m`$，系数分别由 $`a_c`$ 和素数指示函数给出。写 $`q=dl`$，$`d>1`$ 为导子。将与 $`l`$ 互素的条件分放两列。对 $`d\le H^M`$，用 [Siegel–Walfisz 定理 7.2](https://ocw.mit.edu/courses/18-156-projection-theory-spring-2025/mit18_156_s25_lec07.pdf#page=1) 在素数列的两个端点取差，对单位类求和，并删去整除 $`l`$ 的至多 $`O(H)`$ 个素数，仍可节省任意对数幂。另一列用平凡界，$`1/\varphi(dl)\le1/(\varphi(d)\varphi(l))`$，小导子总损失只有固定对数幂。

对 $`D< d\le2D`$，$`D\ge H^M`$，用乘法大筛和 Cauchy。乘法大筛可直接由[加法大筛定理 1](https://www.renyi.hu/~gharcos/large_sieve.pdf#page=1)得到。将本原特征用 Gauss 和展开，模长为 $`\sqrt d`$，对单位类使用特征正交性，便把带 $`d/\varphi(d)`$ 权的二次矩控制在既约分数上的加法二次矩内。因此固定 $`l`$ 时，除去外面的 $`H`$，该块至多为常数乘

```math
\frac{\sqrt{(R+D^2)(S+D^2)RS}}{D\varphi(l)}
\ll \frac{m/H^M+2m^{1-\lambda/2}+m/H^B}{\varphi(l)} .
```

最后一项使用了 $`D\le\sqrt m/H^B`$。取 $`M,B`$ 足够大可抵消所有盒、导子块和 $`\sum_l1/\varphi(l)\ll H`$。

若 $`(q,m)>1`$，有贡献的 $`x`$ 必被某个 $`p\mid m`$、$`p\ge m^\lambda`$ 整除，合计 $`O_\lambda(m^{1-\lambda})`$ 个整数。每个正数 $`m-x`$ 的除数权总和为 $`m^{o(1)}`$。单位类主项中放回与 $`q`$ 不互素的 $`x`$，每个模数至多损失 $`O_\lambda(Hm^{1-\lambda}/\varphi(q))`$。最后，单个绝对误差 $`\ll_\lambda mH^2/q`$，故用 Cauchy 将无权的任意精度与双倍除数幂的平凡界结合即得 (4)。

## 3. 平方根附近与截断以后的主项

将 $`W_j`$ 截到 $`d\le D_*=\sqrt m/H^L`$，$`L`$ 为将要选取的大常数。由 [015 式 (1)](015-endpoint.md) 的证明，左侧 $`P(x)`$ 可换成 $`|U(x)|`$。确实 $`|U|\le H/\lambda`$，且 $`U(x)\ne0`$ 使 $`x`$ 没有小于 $`m^\lambda`$ 的素因子。015 第 3 节的第一道筛只需将 $`Y`$ 换为 $`m^{\min(1/100,\lambda/2)}`$，仍省去常数乘 $`H`$。其余步骤相同。

对 $`y=m-x>1`$ 用

```math
\frac{(\log y-2\log d)_+^j}{(\log y)^{j-1}}
=2j\int_0^{H/2}\mathbf1_{d\le e^t}\mathbf1_{y\ge e^{2t}}
  \left(1-\frac{2t}{\log y}\right)^{j-1}dt .
\qquad (5)
```

$`j=1`$ 时最后因子恒取 1。对 $`d>D_*`$ 的尾段，先在同一个 $`y`$ 上将区间内的 $`\mu(d)`$ 相加，再取绝对值。积分范围长至多 $`Lh`$，额外因子至多 1，故尾误差 $`O_{\lambda,L}(mH^{-0.08})`$。

在截断和中，先删去 $`y<m^{0.8}`$，把 $`\mu^2(y)`$ 按 $`r^2\mid y`$ 展开到 $`r\le H^K`$，与 [016 第 5 节](016-paired.md) 相同，Cauchy 和固定阶除数矩允许取 $`K`$ 使误差小于 $`mH^{-3}`$。这里的 $`K`$ 与上一节的网格精度独立。固定 $`t`$，按 $`q=[r^2,d]`$ 合并，系数至多为 $`\tau(q)^2`$。取 (4) 的精度为 6，最后令 $`L\ge B+2K`$。式 (5) 中依赖 $`y`$ 的乘子在所取区间上单调，值在 0 和 1 之间。按其水平集积分即可对每个共同区间用 (4)，总误差 $`O(mH^{-5})`$。

主项中仍需保留 $`U(x)`$ 的离散求和。换回积分次序，固定每个 $`x`$，令 $`T=\sqrt y`$，$`X=\min(T,D_*)`$。写 $`d=ab`$，$`a=(d,r)`$。此时乘在 $`U(x)`$ 上的是

```math
\frac{2^j}{(\log y)^{j-1}}
\sum_{\substack{r\le H^K\\(r,m)=1}}\frac{\mu(r)}{\varphi(r^2)}
\sum_{a\mid r}\mu(a)
\sum_{\substack{b\le X/a\\(b,mr)=1}}
\frac{\mu(b)}{\varphi(b)}\log^j\frac{T}{ab}.
\qquad (6)
```

一次情形用 016 式 (5) 第二行，只有 $`r=1`$ 留下主项。二次情形最内层为

```math
2\mathfrak S(mr)\log(T/a)+O_K(h^{O(1)}) .
\qquad (7)
```

为核对误差，按 016 第 3 节写成 $`\mu(b)/b`$ 与 $`c(l)`$ 的狄利克雷卷积。对基础系数，用莫比乌斯部分和界和分部求和补齐后，零次、一次、二次对数和分别由 $`1/\zeta(1+s)`$ 在 0 处的值和前两阶导数给出。故对 $`l\le\sqrt{X/a}`$，基础二次和为 $`2\log(T/(al))+O(1)`$，更大 $`l`$ 的尾同 016 可省任意对数幂。还需

```math
\sum_l |c(l)|(1+\log l)\ll h^{O(1)} .
```

在 $`p\nmid mr`$ 处局部非常数部分连对数权是 $`O((1+\log p)/p^2)`$。在 $`p\mid mr`$ 处，未标记乘积为 $`\prod_{p\mid mr}(1-1/p)^{-1}\ll h`$，标记一次另花 $`\sum_{p\mid mr}\log p/(p-1)\ll h`$，在 $`H^2`$ 处分开即得。这证明了 (7)。

因 $`\log a\le Kh`$，可将 (7) 的主项换成 $`\mathfrak S(mr)\log y`$。再用 $`\sum_r\tau(r)/\varphi(r^2)<\infty`$ 和 $`\sum_{a\mid r}\mu(a)=\mathbf1_{r=1}`$，得 (6) 为 $`2j\mathfrak S(m)+O_K(h^{O(1)}/H)`$。最后 $`\sum_{x<m}|U(x)|\ll_\lambda m`$，因为所有 $`x`$ 均无小素因子，用 015 第 3 节的单类筛即可。补回删去的短区间后，误差符合 (1)。逐个 $`c`$ 选取误差的符号作为 $`a_c`$，即证 (1)。

## 4. 两种权留下了哪些层

当 $`y`$ 平方自由且有 $`k`$ 个素因子时，用互补除数把完整二次和写成

```math
\sum_{d\mid y}\mu(d)(\log y-2\log d)^2
=(1+(-1)^k)(\log y)W_2(y).
```

左边是二次多项式的 $`k`$ 重差分，$`k\ge3`$ 时为零。因而 $`W_2`$ 在偶数层只保留二因子。若 $`y=pq`$，$`p< q`$，写 $`a=\log p,b=\log q`$，则

```math
W_1(y)=2a,\qquad W_2(y)=4ab/(a+b),\qquad
Z(y)=2a(b-a)/(a+b)>0 .
```

在素数上两种权均为 $`\log y`$。但奇数层并未消失。例如三个归一化对数都趋于 $`1/3`$ 时，$`Z(y)/\log y`$ 趋于 $`1-3(1-2/3)^2=2/3`$。所以 (3) 不能直接给出两个二因子数相加的下界。下一步检验把两端素因子个数的奇偶性强制设为相反时，能否仍满足 (2) 的所有主项。

## 5. 核验范围

[LayersBV.lean](../lean/LayersBV.lean) 在 Lean 4.36.0 和同 009 的 Mathlib 下严格通过，仅标准三公理。可运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/LayersBV.lean
```

| 定理 | 已核验的有限步骤 |
| --- | --- |
| BOC.LayersBV.dual | 从任意有界实权到逐余因子绝对误差和 |
| BOC.LayersBV.reflectSq | 遍历互补除数时的二次正部公式 |
| BOC.LayersBV.third | 三次差分消去任意平移的二次项 |
| BOC.LayersBV.pair | 二因子层差权的分子与严格正性 |

分布估计、端点处理、渐近式和逐组结论仍是纸面证明。原题的中心下界尚未证明。
