# 098 · 用小有理数改变同余类

2026-12-14 · [题面](../README.md) · [固定窗口](097-jacobi-prune.md) · [Lean](../lean/DilationFrame.lean)

把 Jacobi 和按乘积特征的奇偶性分为两半。如果某个充分大的偶数违反题面下界，那么在几乎所有以下模数上，两半都要给出负偏差。还可以在看到每个模数的全部系数之后，任意选取一个短特征和的模平方作权，结果仍然成立。

## 1. 矩阵估计

采用 [096](096-step-recovery.md) 的纸面输入及 [097](097-jacobi-prune.md) 的记号 $`m,V_m,W,B_q[m;a]`$。改变其中的三个参数，取

```math
 Q=n^{14/25},\qquad T=n^{2/25},\qquad Y=QT=n^{16/25}.
```

仍对 $`Q< q\le2Q`$ 中不整除任何 $`v\in V_m`$ 的素数取平均。令 $`I_R=\{r\in\mathbb Z:1\le |r|\le R\}`$，$`1\le R\le n^{1/25}`$。定义实矩阵

```math
 A_q(v)_{rs}=B_q[m;rv/s],\qquad r,s\in I_R.
```

右边的除法在模 $`q`$ 意义下进行。令 $`\|A\|_{\rm HS}^2=\sum_{r,s}|A_{rs}|^2`$。本节的主要估计为

```math
 \mathbb E_q \max_{v\in V_m}\|A_q(v)-D(v)\mathrm{Id}\|_{\rm HS}^2
 \ll R^2 n^{-2/25+o(1)} .\qquad (1)
```

这里不假定矩阵对称。每个固定 $`0<\delta<1/25`$，取 $`R=n^\delta`$，右边有幂次节省。关键在非对角项，变动的同余类离开了光滑窗的实中心。

## 2. 先算误差项和修正项

固定 $`v,r,s`$。同时改变两个符号可令 $`s>0`$。置 $`b=rv`$，$`A=b/s-m`$ 为实偏移。若 $`r\ne s`$，则

```math
 n^{24/25}\ll |A|\ll n^{26/25}
```

因为 $`A=(r-s)v/s+(v-m)`$ 且 $`|v-m|\le\sqrt{2n}`$。因此 $`su=b`$ 在 $`|u-m|\le3Y`$ 内只能在对角情形出现，这时 $`u=v`$ 的权恰好是 1。

暂用同余指标 $`\mathbf1_{su\equiv b\bmod q}`$，令 $`u=x+y`$，允许非单位输入。固定其余任一 $`u`$，非零整数 $`su-b`$ 的模至多 $`O(n^{26/25})`$，它只有有界多个大于 $`Q`$ 的素因子。每个模数有 $`O(T)`$ 项，故由 Cauchy 和 [096 式 (1)](096-step-recovery.md) 得

```math
 \mathbb E_q\left|\sum_{\substack{su\equiv b\bmod q\\su\ne b}}
 W((u-m)/Y)D(u)\right|^2
 \ll (T/Q)n^{3/8+o(1)}=n^{-0.105+o(1)} .
```

处理 $`(u/n)\mathfrak S(u)`$ 时先把 $`u/n`$ 换成 $`m/n`$，误差 $`O(TY(\log\log n)/n)`$。096 第 4 节的非单位项、三个同余修正仍分别花费 $`O(TH^2/n)`$、$`O(TH^2/q)`$。常数修正中，误差部分至多 $`n^{o(1)}\sqrt{Y n^{3/8}}/Q`$，奇异级数部分至多

```math
 n^{o(1)}\left(\frac{\sqrt Y}Q+\frac{Y^2}{Qn}\right).
```

这些误差的平方均在 $`n^{-2/25+o(1)}`$ 内。

## 3. 奇异级数的三个区间

按 [004](004-truncation.md) 展开，只需控制

```math
 \sum_d f(d)\sum_{\substack{su\equiv b\bmod q\\2d\mid u}}
 W((u-m)/Y),\qquad f(d)=\prod_{p\mid d}\frac1{p-2},
```

其中 $`d`$ 为奇平方自由数。固定任意充分小的 $`\epsilon>0`$，置 $`D_0=Tn^{-\epsilon}`$、$`D_1=n^{3/25}`$。

- $`d>D_1`$ 时，对每个 $`u`$ 用约数界，合计 $`\ll Tn^{o(1)}/D_1=n^{-1/25+o(1)}`$。
- $`d\le D_0`$ 时，$`u`$ 在模 $`2dq`$ 的一个余类中。用 Poisson 求和，积分为零，余频由 $`Y/(2dq)\gg n^\epsilon`$ 任意省幂。
- $`D_0< d\le D_1`$ 时，先处理对角情形。按 097 第 1 节令 $`\lambda=q/Q`$ 并使用函数及其参数导数的平方积分。对固定参数，096 第 3 节把模数替换为均匀单位的误差为 $`O(T^2Q^{-1/2}n^{o(1)})=n^{-0.12+o(1)}`$，因为所需的最小公倍数至多 $`D_1^2=n^{0.24}\le\sqrt{Q/3}`$。均匀模型仍由同处的条件独立估计控制为 $`n^{o(1)}/D_0`$。这里模数分布只需 095 在尺度约 $`Q/3`$、导子至多 $`D_1^2`$ 的估计。

余下是中段非对角的平方平均。这个步骤不要求素数上的指数和估计。

## 4. 倒数相位

写 $`su=b+tq`$，则 $`t\equiv t_0=-bq^{-1}\pmod{2ds}`$。对 $`t`$ 作 Poisson 求和，各个 $`d`$ 的内和为

```math
 \frac{Y}{2dq}\sum_{k\ne0}
 \widehat W\left(\frac{kY}{2dq}\right)
 e\left(\frac{k t_0}{2ds}+\frac{k A}{2dq}\right).\qquad (2)
```

在取模数平均前，把 $`(q,2ds)>1`$ 时的第 $`d`$ 项定义为零。用平方非负性将整个中段的平方和扩到区间内全体整数 $`q`$，归一化只多 $`O(H)`$ 倍。对 (2) 只保留 $`0<|k|\le d n^\epsilon/T`$，尾项任意省幂。除指数函数外，单个权在整个区间的上确界与总变差之和为 $`O_W(T/d)`$，由 $`\widehat W`$ 及其导数的快速下降得到。

展开模平方。对 $`d,d',k,k'`$，先按模

```math
 l=2s\,\mathrm{lcm}(d,d')\le2n^{7/25}
```

分组。每一类内两个 $`t_0`$ 的相位都固定，剩下 $`e(C/q)`$，其中 $`C=A(k/(2d)-k'/(2d'))`$。

若 $`C\ne0`$，则 $`n^{18/25}\ll |C|\ll n^{24/25+\epsilon}`$。在每一类内对任意前缀作二阶导数估计，合并全部类后除以 $`Q`$，得到

```math
 \ll l\sqrt{|C|/Q^3}+\sqrt{Q/|C|}
 \ll n^{-2/25+\epsilon/2}.\qquad (3)
```

为看清 (3)，写 $`q=a+lj`$，相位的二阶导数模长与 $`\lambda_0=l^2|C|/Q^3`$ 同阶。长度 $`N`$ 的整数和为 $`O(N\sqrt{\lambda_0}+1/\sqrt{\lambda_0})`$。当 $`\lambda_0`$ 小时，导数单调，跨越 $`O(1+N\lambda_0)`$ 个单位区间。在导数距整数不超过 $`\sqrt{\lambda_0}`$ 处，每一段含 $`O(1+1/\sqrt{\lambda_0})`$ 个整数。其余各段的一阶差分单调，去掉端点后，距整数至少 $`\sqrt{\lambda_0}`$ 且不跨整数。以 $`1/(e(\Delta)-1)`$ 乘相邻指数项之差再求和，因该因子的上确界和变差为 $`O(1/\sqrt{\lambda_0})`$，每段得到同样的界。较大的 $`\lambda_0`$ 直接用项数。代入 $`N\ll Q/l`$ 即得 (3)。

分部求和吸收光滑权，剩下的系数绝对值总和至多

```math
 \ll\left(\sum_{D_0< d\le D_1}f(d)\frac{T}{d}
                 \frac{d n^\epsilon}T\right)^2\ll n^{2\epsilon+o(1)} .
```

若 $`C=0`$，设 $`g=(d,d')`$，则 $`k/d=k'/d'=j/g`$。非零选择数至多 $`2g n^\epsilon/T`$。相应贡献不超过

```math
 n^{\epsilon+o(1)} T\sum_{d,d'>D_0}\frac{(d,d')}{d^2d'^2}
 \ll n^{\epsilon+o(1)} T D_0^{-2}.
```

最后一步用 $`(d,d')\le\sum_{h\mid d,\ h\mid d'} h`$ 并在 $`h=D_0`$ 分段，吸收一个对数。令 $`\epsilon`$ 任意小，得到所需的 $`n^{-2/25+o(1)}`$。至此每个矩阵元都已估计，对 $`r,s`$ 和 $`O(H)`$ 个 $`v`$ 求和便得 (1)。

## 5. 允许按模数选择权

把 097 式 (3) 按 $`\eta=\chi\psi`$ 分组，记 $`B_q[m;a]=\sum_\eta c_q(\eta)\overline\eta(a)`$。这里只用有限特征展开，未把 097 的逐特征估计用于较大的导子。对任意 $`\sum_{r\in I_R}|z_r|^2=1`$ 定义

```math
 P_z(\eta)=\left|\sum_{r\in I_R}z_r\overline\eta(r)\right|^2 .
```

由正交性，$`P_z`$ 在全体特征上的平均为 1。用 $`z_r\overline{z_s}`$ 加权矩阵元再求和得到

```math
 \left|\sum_\eta c_q(\eta)\overline\eta(v)P_z(\eta)-D(v)\right|
 \le\|A_q(v)-D(v)\mathrm{Id}\|_{\rm HS}.
```

因此对固定 $`0<\delta<1/25`$ 和 $`R=n^\delta`$，若 $`m`$ 违反原题，则对几乎所有这些 $`q`$，同时对全部这样的 $`z`$ 都有

```math
 \Re\sum_\eta c_q(\eta)P_z(\eta)\mathcal D_m\overline\eta<-1/2304 .
```

这由 (1)、Markov 不等式及 096 式 (2) 得到。特别地，取 $`z_1=1/\sqrt2`$、$`z_{-1}=\pm1/\sqrt2`$，其余为零，则 $`P_z`$ 分别为偶特征、奇特征指标的两倍。每一半的未加权实部都须小于 $`-1/4608`$。要证原题，还须排除这样的同时负偏差。

## 6. 核验范围

[DilationFrame.lean](../lean/DilationFrame.lean) 按 [009](009-marks.md) 的环境严格核验，仅标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.DilationFrame.weightedError | 归一化复向量的二次型误差受矩阵元平方和控制 |
| BOC.DilationFrame.mask | 特征型矩阵的二次型恰等于模平方加权 |
| BOC.DilationFrame.powers | 两种非零相位损失与各截断指数的有理数核算 |

式 (1)–(3)、均方输入和实际违反点的推论为纸面结果。原题未证。
