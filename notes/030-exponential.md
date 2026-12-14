# 030 · 逐个偶数的指数权与除数位置

2026-12-14 · [题面](../README.md) · [前一篇](029-mark-density.md) · [Lean](../lean/Exponential.lean)

把素数对计数放到一个二元整函数在原点的混合导数里。正实轴上的权非负，虚轴上的增长可以用上筛控制。这里将 [024](024-collapse.md) 的乘积截点换成两个独立的位置变量。这样既能找出哪些位置仍可能贡献误差，也能对不等的两个参数给出指数衰减率。

## 1. 结论

对偶数 $`m`$ 写 $`H=\log m`$，$`v_a=(\log a)/H`$，用 [013](013-layers.md) 的完整奇异级数 $`\mathfrak S(m)`$。设 $`s,t`$ 为复数，定义

```math
\begin{aligned}
A_s(x)&=\sum_{a\mid x}\mu(a)e^{-s v_a}
=\prod_{p\mid x,\ p\ {\rm prime}}(1-e^{-s v_p}),\\[3pt]
M_m(s,t)&=\frac{H^2}{m\mathfrak S(m)}
\sum_{\substack{x+y=m\\x,y>1,\ (x,y)=1}} A_s(x)A_t(y).
\end{aligned}
```

乘积只取不同素因子，不要求平方自由。对实 $`s\ge0`$，$`A_s(x)\ge0`$。由莫比乌斯反演，$`A'_0(x)=\Lambda(x)/H`$。写 $`R(m)`$ 为全部有序素数对的对数权之和，有

```math
\partial_s\partial_t M_m(0,0)
=\frac{R(m)}{m\mathfrak S(m)}+O(m^{-1/2}H^3).
\qquad (1)
```

高次素数幂只涉及 $`O(\sqrt m H)`$ 个点，不互素的素数对至多一个。

**纸面结论。** 这族整函数在紧集上一致有界。任一偶数序列趋于无穷时均有局部一致收敛的子列。每个极限 $`M`$ 对所有实 $`s,t\ge0`$ 满足

```math
\boxed{
|M(s,t)-st|\ll
(1+s)^{4/\pi}(1+t)^{4/\pi}
\exp\left(-\frac{s+t}{2}-\frac{\min(s,t)}{38}\right).}
\qquad (2)
```

常数独立于所取子列。特别地，先对偶数取上极限，有

```math
\limsup_{m\to\infty}|M_m(s,s)-s^2|
\ll (1+s)^{8/\pi}e^{-39s/38}.
```

第 4 节还给出同时增长的参数下、保留算术主项的有限尺度估计。两种结论都没有把大参数界直接求导到原点。

## 2. 不对莫比乌斯展开逐项取绝对值

先给出一个适用于两列权的上筛。若对素数有 $`0\le f(p),g(p)\le 2`$，则

```math
\frac{H^2}{m\mathfrak S(m)}
\sum_{\substack{x+y=m,\ x,y>1\\(x,y)=1}}
\prod_{p\mid x} f(p)\prod_{p\mid y} g(p)
\ll\exp\left(\sum_{p\le m}\frac{f(p)+g(p)}p\right).
\qquad (3)
```

下文乘积中的 $`p`$ 只取素数。这里需要右边指数里精确的系数 1。为此在 [026 式 (3)](026-box-average.md) 的证明中，保留指定素数的实际代价 $`\prod_{p\mid D}(1-2/p)^{-1}`$，不放宽成 $`3^{\omega(D)}`$。指定素数都不整除 $`m`$，故均为奇素数。

具体地，令 $`\delta=1/10`$。对一对整数，选 $`u=64,128,256,\ldots`$ 中首个使 $`z=m^{1/u}`$ 以下（包含端点）整除 $`xy`$ 的不同素数之积不超过 $`m^\delta`$ 的值。如果 $`u>64`$，按 [017 第 3 节](017-absolute.md) 从 $`(z,z^2]`$ 补入整除 $`xy`$ 的不同素数，直到乘积第一次超过 $`m^\delta`$。记所得数为 $`D`$，初始尺度不补。则 $`D\le m^{2\delta}`$，其余素因子都大于 $`z`$，至多 $`2u`$ 个。

固定 $`D`$ 和各素因子的归属。模 $`D`$ 只有一个类。筛去其余不超过 $`z`$ 的素数，由上述上筛，点数至多

```math
\ll \frac{m\mathfrak S(m)}{H^2}\frac{u^2}D
 \prod_{p\mid D}(1-2/p)^{-1}.
```

确实 $`4\log z\le H/16`$，与可用的分母上限 $`\sqrt{m/D}`$ 留有余量。若 $`z<2`$，直接按模 $`D`$ 计数也给出此界。其余素数的权积至多 $`4^u`$。除初始尺度外，乘上大于 1 的 $`D^{Bu/H}e^{-B\delta u}`$，其中 $`B`$ 为足够大的固定常数。放宽 $`D`$ 的求和后得到的欧拉乘积至多

```math
\prod_{2< p\le z^2}
\left(1+\frac{(f(p)+g(p))p^{Bu/H}}{p-2}\right)
\ll_B \exp\left(\sum_{p\le m}\frac{f(p)+g(p)}p\right).
```

这里 $`p^{Bu/H}-1\ll_B u v_p`$，且 $`\sum_{p\le z^2}v_p/p\le 4/u`$。分母的改动只损失收敛的平方倒数和。初始尺度不需额外因子。求和 $`u^2 4^u e^{-B\delta u}`$ 即得 (3)。

对复数 $`s`$，取 $`c_s=\max(0,-\Re s)`$，逐素数有

```math
|1-e^{-s v_p}|\le e^{c_s v_p}\min(2,|s|v_p).
```

一侧的 $`v_p`$ 之和至多 1。由 (3) 和素数倒数和的 Mertens 估计，在 $`v_p=1/|s|`$ 处分开，得到对一切参数的界

```math
|M_m(s,t)|\ll e^{c_s+c_t}(1+|s|)^2(1+|t|)^2 .
\qquad (4)
```

这也给出正规性。对固定实 $`\xi`$，直接用 $`f(p)=|1-e^{-i\xi v_p}|`$ 有

```math
\lim_{m\to\infty}\sum_{p\le m}\frac{f(p)}p
=\int_0^1 |1-e^{-i\xi v}|\frac{dv}v
\le\frac4\pi\log(1+|\xi|)+O(1).
```

远离零时按区间取极限，$`v\le b`$ 的部分至多 $`2|\xi| b`$。最后一个界用周期函数 $`2|\sin(w/2)|`$ 的均值 $`4/\pi`$，减去均值后在 $`[1,\infty)`$ 对 $`dw/w`$ 分部积分。由 (3) 得到

```math
|M(i\xi,i\eta)|\ll (1+|\xi|)^{4/\pi}(1+|\eta|)^{4/\pi}.
\qquad (5)
```

## 3. 误差可以出现在哪里

将 $`M_m`$ 中的乘积换为 $`\sum_{a\mid x,b\mid y}\mu(a)\mu(b)F(v_a,v_b)`$，记结果为 $`T_m(F)`$。设 $`F`$ 在平面上光滑、紧支撑。定义

```math
\mathcal K=\{(u,v)\in[1/2,1]^2:
 14(u+v)+5\max(u,v)\ge17\}.
```

取光滑函数 $`\psi`$，在 $`[0,1/5]`$ 上为 1，在 $`[1/4,\infty)`$ 为零，记 $`\Psi(u,v)=\psi(u)\psi(v)`$。若 $`F`$ 在 $`\mathcal K`$ 的某邻域为零，则对任意固定 $`A>0`$ 有

```math
T_m(F)=T_m(\Psi F)+O_{F,A}(H^{-A}).
\qquad (6)
```

以下证明中，固定支撑及与该集合的正距离后，误差常数只需乘 $`F`$ 的有限阶导数范数。用有限个开矩形与光滑分割处理 $`(1-\Psi)F`$ 在单位方块上的支撑。该支撑离原点有固定距离。

**一侧短。** 设 $`v<1/2`$，矩形取小使 $`b\le m^{1/2-\epsilon}`$，$`\epsilon>0`$ 固定。

- 若 $`u<1/2`$，两模数都小。[024 第 3 节](024-collapse.md) 的密度为 $`\varphi(m)/(mab)`$，要求 $`(ab,m)=(a,b)=1`$，每对取整误差 $`O(\tau(m))`$。在至少一侧有 $`a\ge m^c`$ 或 $`b\ge m^c`$，$`c>0`$ 固定，密度和在该侧用莫比乌斯消去。
- 若 $`u\ge1/2`$，可取整个矩形在 $`u>1/3`$ 内。写 $`d=x/a`$，则 $`d\le m^{2/3}`$，$`\mu(a)=\lambda(x)\lambda(d)\mu^2(x/d)`$。对矩形内的光滑权作傅里叶反演，左侧相位分成 $`x^{i\xi/H}d^{-i\xi/H}`$，右侧为 $`b^{i\eta/H}`$。保留 $`d,b`$ 的上述上限即可，其他限制由反演恢复。按 024 第 5 节展开 $`r^2\mid x/d`$ 和 $`c'\mid(x,m)`$，截到 $`r\le H^J,c'\le m^{1/12}`$。较大的项由倍数点数与固定阶约数矩吸收，$`J`$ 可按所需精度选取。合并模数 $`[dr^2,c']\le m^{3/4}H^{2J}`$，系数至多为约数函数的固定次幂。由 [014 第 2 节](014-parity.md) 的单侧定理有任意对数节省。对 $`x`$ 分部求和的代价至多 $`1+|\xi|`$，可对频率积分。

另一端短时反射即可。上面在正幂范围用的消去为

```math
\sum_{\substack{a\ge X\\(a,k)=1}}\frac{\mu(a)}a
\ll_{c,N} H^{-N},\qquad X\ge m^c,\quad k\le m^3 .
\qquad (7)
```

由[莫比乌斯部分和界](https://arxiv.org/abs/2208.06141)分部求和，再按 [016 式 (5)](016-paired.md) 卷积去除 $`p\mid k`$。具体地，卷积系数为支撑在这些素数生成的半群上的 $`1/l`$，其 $`l^{1/\log H}`$ 加权和至多为固定对数幂。按 $`l\le\sqrt X`$ 与否分开即得。这里正幂下限可以任意固定，不必固定成 016 的 $`1/5`$。

**两侧都长。** 在 $`u,v\ge1/2`$ 且不属于 $`\mathcal K`$ 的点，可取一个小矩形，使其上端点仍满足以下两个严格不等式。记 $`P=u+v`$，$`r=\max(u,v)`$。

```math
\frac12+\frac7{20}(2P-1)+\frac r4 <1,\qquad
\frac12+\frac38(2P-1)+\frac{P-1+r}{8}<1.
```

第一式即 $`14P+5r <17`$，它在 $`r\ge1/2`$ 时也蕴含第二式 $`7P+r <8`$。在 [023 第 3.2 节](023-hyperbola.md) 的取整估计中，直接使用这两个指数，依据是 [Bettin–Chandee 定理 1](https://arxiv.org/pdf/1502.00769#page=2)。该处 Poisson 求和与保留第三个频率的证明只需在非平凡块上两个模数去掉公因子后都至少为固定正幂，且上述指数有余量。这里两个上端都可取在 $`0.6`$ 以下，若该处的 $`gUV>m^{1-\eta}`$，则 $`U,V\gg m^{0.4-\eta}`$。

按 024 第 4 节先限制 $`(ab,m)=1`$，再展开 $`c'\mid(x,m)`$。只需留 $`c'\le m^{\epsilon'}`$，因为其余点总成本为 $`m^{1-\epsilon'+o(1)}`$。取 $`\epsilon'`$ 足够小让模数 $`c'a,b`$ 仍有上述余量。固定 $`c'`$ 后在两列上限制矩形，傅里叶反演使系数分离。取整误差有幂次节省。相容时密度为 $`1/(c'ab)`$，还要求 $`(a,b)=1`$，直接在 $`a`$ 上用 (7) 和分部求和即得。去掉 $`x=1`$ 或 $`y=1`$ 的代价为归一化前的 $`m^{o(1)}`$。这证明了 (6)。

## 4. 短矩形的主项与有限尺度

对正实 $`s,t`$ 定义

```math
D_m(s,t)=\frac{H^2}{\mathfrak S(m)}
\frac{\varphi(m)}m
\prod_{p\nmid m}(1-p^{-1-s/H}-p^{-1-t/H}).
```

记 $`E_{s,t}(u,v)=e^{-su-tv}`$。对固定 $`A,B>0`$，一致于 $`H^{-B}\le s,t\le H^B`$，有

```math
T_m(\Psi E_{s,t})=D_m(s,t)+O_{A,B}(H^{-A}).
\qquad (8)
```

用两小模数的密度。先在 $`a`$ 上去掉 $`\psi`$ 并延到无穷，由 (7) 及分部求和，外层只损失 $`O(H)`$。然后对 $`a\le m`$ 在 $`b`$ 上同样处理。对 $`a>m`$ 的部分改为先在 $`a`$ 上用 (7)，另一侧绝对求和至多 $`1+H/t`$。于是可以对整个无穷双和取欧拉乘积。

提出 $`\zeta(1+s/H)^{-1}\zeta(1+t/H)^{-1}`$ 后，余下局部因子在零参数处的乘积连同 $`\varphi(m)/m`$ 恰为 $`\mathfrak S(m)`$。对 $`p\nmid m`$，令 $`X=p^{-1-s/H},Y=p^{-1-t/H}`$，余因子为 $`1-XY/((1-X)(1-Y))`$，在 $`p\ge3`$ 时远离零。对 $`s/H,t/H`$ 的对数导数为 $`O((\log p)/p^2)`$。对 $`p\mid m`$ 则为 $`O((\log p)/p)`$，在 $`H^2`$ 处分开，和为 $`O(\log H)`$。因此在 $`(s+t)\log H\le H/2`$ 时

```math
D_m(s,t)=st\left(1+O\left(\frac{(s+t)\log H}{H}\right)\right).
\qquad (9)
```

取任意固定 $`0<\epsilon<1/4`$，记

```math
h(s,t)=(s+t)/2+\min(s,t)/38 .
```

在 $`\mathcal K`$ 上有 $`u+v\ge39/38`$，因为 $`\max(u,v)\le u+v-1/2`$。故 $`su+tv\ge h(s,t)`$，在两个点 $`(1/2,10/19)`$ 和 $`(10/19,1/2)`$ 之一取等。选光滑函数 $`\chi`$，在 $`\mathcal K`$ 附近为 1，支撑在其足够小的邻域内，使 $`\chi\Psi=0`$ 且支撑上 $`su+tv\ge h(s,t)-\epsilon(s+t)/2`$ 对所有非负参数成立。

对 $`(1-\chi)E_{s,t}`$ 应用 (6)，再用 (8)。为保持紧支撑，可在每个坐标上乘一个在 $`[0,1]`$ 为 1、在 $`[-1/(1+s+t),2]`$ 外为零的光滑截断，各固定阶导数至多为 $`1+s+t`$ 的固定次幂。因此只需在 (6) 多取固定次数的对数节省。余下的 $`T_m(\chi E_{s,t})`$ 由 (4) 在虚轴上的界和傅里叶反演，至多为 $`\chi E_{s,t}`$ 到八阶偏导数的最大值乘固定常数。事实上对每个坐标各分部积分四次即可。用剩下的 $`\epsilon(s+t)/2`$ 吸收多项式，得到在 (8) 同一范围上的有限尺度结论

```math
\boxed{
|M_m(s,t)-D_m(s,t)|\ll_{\epsilon,A,B}
 e^{-h(s,t)+\epsilon(s+t)}+H^{-A}.}
\qquad (10)
```

例如取 $`s=t=2\log H`$，$`\epsilon=1/8`$，由 (9)、(10) 及 $`\mathfrak S(m)\ll\log H`$ 得

```math
H^2\sum_{\substack{x+y=m,\ x,y>1\\(x,y)=1}} A_s(x)A_s(y)
= m\mathfrak S(m)s^2+O\left(m\frac{(\log H)^5}{H}\right).
\qquad (11)
```

这里的误差已经是 $`o(m)`$，但左边含有合数。

## 5. 极限中的准确衰减率

取任一局部一致极限 $`M`$。对固定 $`s,t>0`$，紧支撑部分 $`T_m(\chi E_{zs,zt})`$ 沿同一子列收敛到整函数。这由傅里叶反演、(4) 和支配收敛得到，对 $`z`$ 的紧集一致。对正实 $`z`$，由 (6)、(8)、(9) 知道极限为

```math
G(z)=M(zs,zt)-z^2st .
```

由恒等定理对所有复数 $`z`$ 成立。在 $`\Re z\ge0`$，同一傅里叶估计给出

```math
|G(z)|\ll_{\epsilon,s,t}
 (1+|z|)^8\exp\big((-h(s,t)+\epsilon(s+t)/2)\Re z\big).
```

取任意 $`\delta>0`$，选 $`\epsilon`$ 使 $`\epsilon(s+t)/2<\delta`$。对下式用右半圆的最大模原理，复幂在右半平面取主支。

```math
\frac{G(z)\exp((h(s,t)-\delta)z)}
 {(1+sz)^{4/\pi}(1+tz)^{4/\pi}(1+\delta z)^9}.
```

在直径上由 (5) 一致有界，常数与 $`s,t,\delta`$ 无关。圆弧上的界随半径趋于无穷而趋零。令半径趋于无穷，在 $`z=1`$ 取值再令 $`\delta`$ 降到零，得到 (2)。任一参数为零时两边函数的差为零。

## 6. 原点的系数还可以是多少

[019](019-shapes.md) 的形状模型中，按素因子个数的奇偶性加权或不加权，得到的一端积分分别为 $`-s e^{-s}`$ 和 $`s`$。这是将 [027](027-marked-series.md) 中 $`D_{L,-1}`$ 和 $`D_{L,1}`$ 作用于 $`e^{-su}`$，再对预算 $`L`$ 在 1 处求导。因此该非负联合模型给出

```math
M_\theta(s,t)=st+\theta st e^{-s-t},\qquad -1\le\theta\le1.
```

误差对应在 $`(1,1)`$ 处读取混合一阶导数，位置属于 $`\mathcal K`$。它满足 (2)，即使 $`\theta=-1`$，原点的混合导数为零。这里没有证明存在这样的整数子列。仅靠 (2) 与正实轴上的非负性，不能排除素数对质量完全消失。

## 7. 核验范围

[Exponential.lean](../lean/Exponential.lean) 用 Lean 4.36.0 与同 [009](009-marks.md) 的 Mathlib 严格通过，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Exponential.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.Exponential.mult | 零点另行定义的实指数算术函数具有乘法性 |
| BOC.Exponential.factor | 正整数上的实指数权乘积公式 |
| BOC.Exponential.nonneg | 非负实参数下的逐点非负性 |
| BOC.Exponential.slope | 实变量在零点的导数为冯·曼戈尔特权除以尺度 |
| BOC.Exponential.region | 两个位置之和的下限 |
| BOC.Exponential.support | 非负线性组合的位置下界 |

上筛、解析估计、极限与模型计算均为纸面推导。冻结命题仍缺中心和二次幂移位之间的单侧比较。下一步检验在 $`(1,1)`$ 附近局部化时，奇偶符号能否与整数上的其他条件联合估计。
