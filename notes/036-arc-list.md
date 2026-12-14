# 036 · 弧心的大导子与素数区间偏差

2026-12-14 · [题面](../README.md) · [前一篇](035-arc-wings.md) · [Lean](../lean/ArcList.lean)

[035](035-arc-wings.md) 留下了两部分。这里处理第二部分的主特征，并将其余可能有显著贡献的特征限制在一张短表中。表只用不带振荡权的素数区间和定义，中心与所有移位共用一张表。以下解析结论为纸面推导。

## 1. 两个还要检验的量

设 $`n`$ 是充分大的偶数，$`m`$ 是 $`n`$ 或 [031](031-parity-transfer.md) 的某个 $`n\pm2^j`$。沿用 [033](033-rational-twist.md) 的参数范围与记号，写

```math
 H=\log m,\quad h=\log H,\quad \alpha=1/100,\quad
 Q=m^{1/300},\quad X=H^{26},\quad n_k=k/(k,m).
```

在 [032](032-four-factors.md) 式 (1) 中先把**全圆**的两个余因子权都换为 $`W=\mu * (j\mapsto j^{-s/H})`$。该文第 4 节去平方因子的估计对每个矩形仍成立，代价 $`O(H^{-1/3})`$。以下只在换权之后分弧。

令 $`H_*=\log n`$。从 $`P_0=(n/2)^\alpha`$ 开始倍增，取全部 $`P=2^i P_0\le 2n`$，$`i\ge0`$。将导子 $`1< d\le(2n)^{1/300}`$ 的本原特征 $`\xi`$ 列入 $`\mathcal E_n`$，当且仅当有一个这样的 $`P`$ 和一个子区间 $`J\subset[P,2P)`$ 满足

```math
 \left|\sum_{p\in J,\ p\ {\rm prime}}\xi(p)\right| > P H_*^{-170}.
 \qquad (1)
```

表长 $`\ll H_*^{343}`$。对任意固定 $`A>0`$，当 $`n`$ 足够大时，表里每个导子都超过 $`H_*^A`$。

在 032 的充分条件中，可以将四变量和换成以下两项之和。

1. 035 的第一部分，即分母 $`k\le Q`$、半径 $`Q/m`$ 的弧以外的积分。
2. 对 $`X< k\le Q`$ 且 $`n_k< X`$，在 $`|t|< T_k=X/n_k-1`$ 取 [034](034-arc-sieve.md) 的 $`I_k`$ 并求和。**两端分别只保留由表中特征诱导的分子投影**。若一对投影的导子是 $`d,e`$，则非零项必须满足

```math
 d\mid k,\qquad e\mid k,\qquad
 \frac{d}{(d,m)}\mid n_k,\qquad
 \frac{e}{(e,m)}\mid n_k,\qquad
 \boxed{\displaystyle\frac{de}{(d,e)^2}\mid n_k.}
 \qquad (2)
```

因此 $`(d,e)>\max(d,e)/X`$。这些条件仅为必要条件。两项都要按 032 做中心与移位的线性组合。若取代后的检验上界为 $`h^4`$，该文的证明仍适用，因其容许固定倍数的损失。

## 2. 为什么同一张表可以用在所有区间

固定一个 $`P`$，用长度为二的幂、含 $`O(P)`$ 个整数的区间覆盖该块。任意子区间都可拆成 $`O(H)`$ 个二进子块，每层至多两个。对每个特征在达到最大值的子区间上用 Cauchy，再将平方和扩至所有二进子块。对任一层逐块用 [Harcos 所列的乘法大筛定理 2](https://users.renyi.hu/~gharcos/large_sieve.pdf#page=1)，系数取本块素数的指示，因 $`(2n)^{2/300}\le P`$，这层的总代价 $`\ll P^2`$。于是

```math
 \sum_{\xi}^{*}\max_J\left|\sum_{p\in J}\xi(p)\right|^2
 \ll H^2 P^2 ,
```

星号只计上述范围的本原特征。代入 (1)，再求和 $`O(H)`$ 个尺度就得到表长界。用 [Siegel–Walfisz 定理 E.3.3](https://web.math.princeton.edu/mathlab/jr02spring/plfrmt.pdf#page=164)，在 $`d\le H_*^A`$ 时按单位类求和，非主特征使主项消失。误差指数可任取，足以负担 $`d`$ 个类，分部求和去掉 $`\log p`$ 后排除了这些导子。这里用到 $`\log P\asymp H`$。

## 3. 表外非主特征的总能量

按 034 的分子变换写 $`D_{k,\chi}(t)`$，记 $`\mathcal R_k`$ 为表外的非主特征，即其本原来源不在表内。对任意一端有

```math
 \left(\sum_{k\le Q}\varphi(k)
 \sum_{\chi\in\mathcal R_k}\int_{-X}^{X}|D_{k,\chi}(t)|^2dt\right)^{1/2}
 \ll H^{-40}.
 \qquad (3)
```

先固定 034 第 3 节的一对块 $`P',U`$，取 $`y=P'U/m`$。素数区间至多跨两个表中尺度，且 $`p>k`$，故只要 $`|v|\le V=H^{60}`$，分部求和给出

```math
 |P_{k,\chi}(v)|\ll P' H^{-170}(1+|v|)\ll P'H^{-100}
 \qquad(\chi\in\mathcal R_k).
```

在每个 $`k,\chi`$ 上先用 034 式 (6) 的核范数 $`O(y^{-1/2})`$，对 $`v`$ 用 Cauchy，然后按 (3) 合并。由 034 式 (4) 第二行，这一块的低频代价至多

```math
 \ll \frac Hm y^{-1/2}P'H^{-100}\sqrt V
       \sqrt{U(U+Q^2V)}
 \ll H^{-69}\sqrt y .
```

对 $`V< L\le m^3`$ 的二进频段 $`L< |v|\le2L`$（首段从 $`L=V`$ 起），在 $`|t|\le X`$ 上只付 $`O(\sqrt X/L)`$ 的核范数。可用更大的特征绝对值和控制特征二次范数，再用 034 式 (5)。因 $`P',U\ge Q^3`$，每段至多付

```math
 \ll Hy\sqrt X (1/L+1/Q)\ll H^{-46}.
```

再远用该文式 (6) 末行的 $`O(\sqrt X m^3/L^3)`$，所得为收敛几何级数。合并 $`O(H)`$ 个频段和 $`O(H^2)`$ 对块，得到 (3)。

对分子用 Parseval，(3) 左边正是重建这些投影后在分子、分母、频率上的二次范数。另一侧任取部分投影，034 式 (2) 给出 $`O(H^4)`$。相位模长为 1，故去掉任一端表外非主特征的代价为 $`O(H^{-36})`$。此处同一分母的分子共用同一积分区间。

按 035 第 4 节，$`\chi\psi`$ 必须通过模 $`n_k`$ 的单位群。故若一端为主特征，另一端的导子就至多为 $`n_k< X`$，不可能在表内。若两端都在表内，由 $`\chi=(\chi\psi)\overline\psi`$ 得 $`d\mid [n_k,e]`$，交换得 $`e\mid [n_k,d]`$。这里方括号表示最小公倍数。于是除去公因子后的两个互素商都整除 $`n_k`$，乘积也整除它。又 $`d\mid k\mid m n_k`$，同理可证 (2) 中另外两条商的整除关系。

## 4. 主特征的平均要保留分母

写 $`\delta=s/H`$，$`D=m^{1/200}`$。令 $`c_k`$ 为 033 的 Ramanujan 和，$`C_k=\sum_{d\le D,\ k\mid d}\mu(d)d^{-1+\delta}`$。对 $`k\le Q`$，$`m^\alpha\le Y\le m`$ 及任意固定 $`N>0`$，有

```math
 \frac1{\varphi(k)}\sum_{u\le Y}W(u)c_k(u)
 =C_k\frac{Y^{1-\delta}}{1-\delta}
 +O_N\left(\frac{\tau(k)^2 Y}{kH^N}\right).
 \qquad (4)
```

先记一个统一的莫比乌斯部分和界。对 $`r\le Q`$、$`Z\ge\exp(H^{1/10})`$、任意固定 $`M>0`$，

```math
 \sum_{l\le Z,\ (l,r)=1}\mu(l)\ll_M Z(\log Z)^{-M}.
 \qquad (5)
```

沿 [030 式 (7)](030-exponential.md) 的方法，记 $`b\mid r^\infty`$ 表示 $`b`$ 的每个素因子都整除 $`r`$。有

```math
 \sum_{b\mid r^\infty}b^{-1+1/h}
 =\prod_{p\mid r}(1-p^{-1+1/h})^{-1}\ll h^{O(1)}.
```

确实，对 $`p\le H^2`$ 使用 $`p^{1/h}\le e^2`$ 及素数倒数和估计，对更大的素数用其个数至多 $`H`$。将 $`\mu(l)\mathbf1_{(l,r)=1}`$ 写成 $`\mu`$ 与这个半群指示的卷积。对 $`b\le\sqrt Z`$ 用 033 第 2 节的 Davenport 界取零相位，提高任意固定对数精度。其余部分至多 $`O(Zh^{O(1)}Z^{-1/(2h)})`$。这就给出 (5)，也允许在分部求和时把上端送到无穷。

在 (4) 中写 $`u=dj`$，展开 $`c_k(dj)=\sum_{r\mid(k,dj)}r\mu(k/r)`$。

- 当 $`d\le D`$，对每个 $`r\mid k`$ 只对 $`r/(r,d)\mid j`$ 求和。带权 $`j^{-\delta}`$ 的和等于相应密度乘从零到 $`Y/d`$ 的积分，误差 $`O(1)`$，由单调性得到。合并密度恰为 $`\mathbf1_{k\mid d}`$，因为也可以对每个既约分子先作完整周期平均。总误差 $`O(D k\tau(k)/\varphi(k))`$，由 $`D Q\le m^{\alpha-1/600}`$ 足够。
- 当 $`d>D`$，固定 $`j\le Y/D`$ 与 $`r\mid k`$，写 $`r'=r/(r,j)`$、$`d=r'l`$。非平方自由的 $`r'`$ 给零，其余留下 $`\mu(r')\mu(l)\mathbf1_{(l,r')=1}`$。两个端点都至少为 $`D/Q=m^{1/600}`$。由 (5) 及 $`r/r'=(r,j)`$，总代价至多

```math
 \ll_M\frac{Y H^{-M}}{\varphi(k)}
 \sum_{r\mid k}\sum_{j\le Y/D}\frac{(r,j)}{j}
 \ll_M\frac{Y H^{1-M}}{\varphi(k)}\tau(k)^2.
```

末步用 $`(r,j)\le\sum_{b\mid(r,j)}b`$。提高 $`M`$ 即证 (4)。

## 5. 在分母求和时去掉幂因子

提取 $`k`$ 后再应用 033 第 3 节的一次矩论证，得到

```math
 HC_k=-s k^\delta\frac{\mu(k)}{\varphi(k)}
         +O(H^{-2/3}/k).
 \qquad (6)
```

具体地，当 $`k`$ 平方自由时，提取因子 $`\mu(k)k^{-1+\delta}`$ 后要计算 $`l\le D/k`$、$`(l,k)=1`$ 上的和。因 $`D/k\ge m^{1/600}`$，由 (5) 和分部求和，在 $`\exp(H^{1/10})`$ 以后截断的代价可为任意负对数幂，正指数损失至多 $`e^s=H^{o(1)}`$。零次矩及带 $`\log l`$ 的一次矩可延长至无穷，由

```math
 \sum_{(l,k)=1}\frac{\mu(l)}{l^{1+z}}
 =\frac1{\zeta(1+z)}\prod_{p\mid k}(1-p^{-1-z})^{-1}
 \qquad(z>0)
```

从右取极限，分别为零与 $`-k/\varphi(k)`$。有限段泰勒余项 $`\ll\delta^2(1+H^{1/10})^3`$。乘回时 $`k^\delta\le e^{s/300}=H^{o(1)}`$，得到 (6)。非平方自由时两项同时为零。

记 $`D_{a,k,1}`$ 为主特征投影。因 $`p>k`$，分子平均后的余因子权恰为 (4) 中的权。在两个端点套用 (4)，分部求和并按 033 式 (5) 换元，对 $`|t|\le X`$ 得

```math
 D_{a,k,1}(t)=H C_k\widehat V_a(t)
      +O_N\left(\frac{\tau(k)^2}{kH^N}\right).
```

端点落在整数上时误差至多一个单点，因 $`k\ll m^\alpha H^{-N}`$ 可吸收，变差 $`O(1+X)`$ 也可吸收。将 (6) 代入后再用 033 第 5 节的 $`L^2`$ 估计与 Plancherel，得

```math
 \left\|D_{a,k,1}+k^\delta\frac{\mu(k)}{\varphi(k)}
 L_a(s)\widehat{\mathbf1}_{(0,1]}\right\|_{L^2[-X,X]}
 \ll \frac{\tau(k)^2}{k H^{2/3}} .
```

下面只对第 1 节第二项的分母求和，记为 $`\sum'_k`$。对每个固定 $`B\ge0`$，

```math
 \sum'_k \frac{\tau(k)^B(1+\log k)}k \ll_B h^{O_B(1)} .
```

写 $`k=g n_k`$，$`g\mid m`$，$`n_k\le X`$。用 $`1+\log k\ll h k^{1/h}`$ 和约数函数的次乘性，分别作欧拉乘积，素数只来自 $`m`$ 的素因子或不超过 $`X`$ 的素数。每个乘积取对数后至多为常数乘相应的 $`\sum p^{-1+1/h}`$，与 (5) 的证明相同，且 $`X^{1/h}=e^{26}`$ 为常数。

主特征配对的分子和是 $`c_k(m)`$。用 $`|c_k(m)|\le k`$、Cauchy 和上面的求和界，两侧替换的总误差为 $`O(H^{-1/2})`$。此时再用 $`k^{2\delta}-1\le 2\delta k^{2\delta}\log k`$，去掉这个因子的代价仅 $`H^{-1+o(1)}`$。故主特征部分等于

```math
 L_a(s)L_b(s)\sum'_k
 \frac{\mu(k)^2 c_k(m)}{\varphi(k)^2}J(T_k)+O(H^{-1/2})
 \ll h e^{-(2-a-b)s}+H^{-1/2}.
 \qquad (7)
```

最后一步由 033 的绝对收敛乘积界给出。乘上 032 的指数因子，仍在允许误差内。这证明第 1 节的归约。

## 6. 核验范围与待解部分

[ArcList.lean](../lean/ArcList.lean) 在 Lean 4.36.0、同 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ArcList.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ArcList.quotient | 从乘积整除关系中去掉公因子 |
| BOC.ArcList.paired | 两个方向的整除关系推出 (2) 最后一项 |
| BOC.ArcList.descent | 导子整除分母时约分后的整除关系 |
| BOC.ArcList.energy | (3) 低频估计所用的有限二次和不等式 |
| BOC.ArcList.count | 从平方和与阈值得到个数界 |

表长、解析估计和整条归约尚未形式化。表长是上界，没有证明表非空，也没有排除一对互为共轭的大导子特征。下一步检查一个本原特征在所有诱导模数上的总贡献，以及二次幂移位有多少能遇到同一个大导子。弧外积分和冻结命题仍未解决。
