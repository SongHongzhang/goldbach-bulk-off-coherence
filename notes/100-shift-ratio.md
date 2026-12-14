# 100 · 用实际移位之比恢复单步偏差

2026-12-14 · [题面](../README.md) · [小有理数](098-dilation-frame.md) · [Lean](../lean/ShiftRatio.lean)

把第 098 篇的乘子换成两个实际移位之比，会多出一整列。它把移位平均放进了以中心为相位的同一组 Jacobi 和。下文还给出一个必须单列的端点，以及直接从 [095](095-half-arc.md) 的 Main 推出所需均方的方法。

## 1. 一组非负权

指定偶数 $`n\le m\le2n`$，令 $`H=\log n`$、$`h=\log H`$、$`L=L_m`$、$`t=2^L`$、$`N=2L`$。写

```math
 U=\{m\pm2^j:1\le j\le L\},\quad V=U\cup\{m\},\quad
 D(v)=\frac{R_\Lambda(v)-v\mathfrak S(v)}n,\quad
 d_0=D(m),\quad \bar d=\frac1N\sum_{u\in U}D(u).
```

用 [097 式 (3)](097-jacobi-prune.md) 的有限展开，选偶函数 $`\psi`$，窗口 $`W(x)=(x\psi(x))'`$，参数改为

```math
 Q=n^{19/20},\qquad Y=n/10,\qquad T=Y/Q .
```

对 $`Q< q\le2Q`$ 且不整除任何标签 $`v\in V`$ 的素数取均匀平均。将 $`B_q[m;a]`$ 按乘积特征分组，定义

```math
 B_q[m;a]=\sum_\eta c_q(\eta)\overline\eta(a),\quad
 A_\eta=c_q(\eta)\overline\eta(m),\quad
 z_\eta=\frac1N\sum_{u\in U}\overline\eta(u/m).
```

除号在模 $`q`$ 下理解。以下是纸面结果。除比例 $`O(n^{-3/100+o(1)})`$ 的模数外，有

```math
 \begin{aligned}
 \sum_\eta A_\eta &= d_0+O(n^{-1/100}),\\[3pt]
 \sum_\eta A_\eta z_\eta &=\bar d+O(n^{-1/100}),\\[3pt]
 \sum_\eta A_\eta \overline z_\eta
   &=O(n^{-1/100}),\\[3pt]
 \sum_\eta A_\eta |z_\eta|^2
   &=\frac{d_0}N+\frac{\mathbf1_{m=t^2+t}}{N^2}D(m+2t+2)+O(n^{-1/100}).
 \end{aligned}\qquad (1)
```

所以 $`\bar d`$ 既等于 $`2\sum_\eta\Re A_\eta\Re z_\eta`$，也等于 $`-2\sum_\eta\Im A_\eta\Im z_\eta`$，两式都有 $`O(n^{-1/100})`$ 误差。由 [003](003-energy.md) 的素数对上界及补素数幂，偶数处 $`D\ll h`$。展开平方得到

```math
 d_0-\bar d=\sum_\eta\Re A_\eta\,|1-z_\eta|^2+O(h/H).
 \qquad (2)
```

这里权非负，特征的系数仍有符号。由 [096 式 (2)](096-step-recovery.md) 的逐点恒等式，若 $`m`$ 违反题面下界，那么充分大时 (2) 右端的和必小于 $`-1/2304`$。该恒等式只需全圆换权、主弧比较与截平估计。下文也不需要 096 的外部均方定理。

## 2. 项目 GRH 给出的较弱均方已经够用

用 095 的 $`P=\sqrt n/H^{16}`$、$`R=\sqrt nH`$ 及宽弧极点 $`B`$，让 $`B`$ 在其余位置为零。取 $`S=\sum_{x\le3n}\Lambda(x)e(x\alpha)`$。由 095 第 4 节在弧外的估计，以及弧内删去极点后同样的逐特征估计，得到

```math
 \|S-B\|_\infty\ll n^{3/4+o(1)},\qquad
 \int|S+B|^2\ll n^{1+o(1)}.
```

弧内用分母 $`d\le P`$、高度 $`R/d`$ 和 Gauss 系数绝对和上界 $`\sqrt d`$。第二式的极点部分用 $`\sum_{d\le P}1/\varphi(d)\ll n^{o(1)}`$。于是 $`\int|S^2-B^2|^2/n^2\ll n^{1/2+o(1)}`$。

求 $`B^2/n`$ 的第 $`v`$ 个 Fourier 系数。对 $`n/2\le v\le3n`$，按分子求和后用 Ramanujan 和的界 $`|c_d(v)|\le(d,v)`$。延长积分和分母的总误差为

```math
 \ll_\epsilon\frac1R\sum_{d\le P}\frac{(d,v)}{d^{1-\epsilon}}
       +\sum_{d>P}\frac{(d,v)}{d^{2-\epsilon}}
 \ll_\epsilon\tau(v)(P^\epsilon/R+P^{-1+\epsilon}).
```

最后一步按公因子求和。全线积分是区间指示函数卷积的值 $`v/n`$，全分母和是 $`\mathfrak S(v)`$，奇数时为零。由 Bessel 得

```math
 \sum_{n/2\le v\le3n}|D(v)|^2\ll n^{1/2+o(1)}.\qquad (3)
```

## 3. 大分母的同余类

固定 $`v,r,s\in V`$，置 $`b=vr`$。本节证明

```math
 \mathbb E_q\left|B_q[m;b/s]-\mathbf1_{s\mid b}D(b/s)\right|^2
 \ll n^{-1/20+o(1)}.\qquad (4)
```

指标为零时整项按零理解。先以 $`su\equiv b\bmod q`$ 代替核，$`u=x+y`$。若 $`su=b`$，因 $`b/s=m+O(\sqrt n)`$，窗口权恰为 1。其余每个 $`u`$ 只会被有界多个模数选到，因为 $`0<|su-b|\ll n^2`$。每行有 $`O(T)`$ 项。由 Cauchy 和 (3)，误差部分的均方至多 $`n^{1/2+o(1)}T/Q=n^{-2/5+o(1)}`$。

[096 第 4 节](096-step-recovery.md) 的非单位项和三个同余修正仍分别为 $`O(TH^2/n)`$ 和 $`O(TH^2/q)`$。常数修正中 $`D`$ 部分由 (3) 至多为 $`n^{3/4+o(1)}/Q`$。写

```math
 G(x)=\frac{m+Yx}n W(x),\qquad \int G=0 .
```

这里用到 $`W`$ 为偶函数且积分为零。由 [004](004-truncation.md) 展开 $`\mathfrak S`$，每个 $`2d`$ 的倍数上的 $`G((u-m)/Y)`$ 总和由变差控制为 $`O(1)`$，所以常数修正中的奇异级数部分至多 $`n^{o(1)}/Q`$。

还需控制未除以 $`q`$ 的奇异级数。除固定因子外它是

```math
 \sum_d f(d)\sum_{\substack{su\equiv b\bmod q\\2d\mid u}}
 G((u-m)/Y),\qquad f(d)=\prod_{p\mid d}\frac1{p-2},
```

$`d`$ 遍历奇平方自由数。取 $`D_0=Tn^{-\epsilon}`$、$`D_1=n^{3/40}`$。超过 $`D_1`$ 的部分由逐个 $`u`$ 的约数界至多 $`Tn^{o(1)}/D_1`$。不超过 $`D_0`$ 的部分由 Poisson 求和任意省幂。对中段用 [098 式 (2)](098-dilation-frame.md) 换成 $`G`$。略去任意省幂的尾部后，第 $`d`$ 项的内和为

```math
 \frac{Y}{2dq}\sum_{0<|k|\le d n^\epsilon/T}
 \widehat G\left(\frac{kY}{2dq}\right)
 e\left(-\frac{kb\overline q}{2ds}
 +\frac{k(b/s-m)}{2dq}\right).
```

逆元按模 $`2ds`$ 取。利用平方非负性，将模数扩到全体整数，损失 $`O(H)`$，各项在 $`(q,2ds)>1`$ 时定义为零。除逆元相位外，每个权的上确界与总变差之和为 $`O(T/d)`$，因为 $`|b/s-m|\ll\sqrt n`$ 且 $`|k|\ll dn^\epsilon/T`$。

## 4. 用四次矩完成逆元和

中段展开平方，记 $`g=(d,d')`$、$`c=d/g`$、$`c'=d'/g`$，令

```math
 M=2sgcc',\qquad j=kc'-k'c.
```

逆元相位为 $`e(-bj\overline q/M)`$。对 $`(Q,2Q]`$ 中任意子区间 $`I`$ 有

```math
 \frac1Q\left|\sum_{\substack{q\in I\\(q,M)=1}}e(-bj\overline q/M)\right|
 \ll \frac{(M,bj)}M+\frac{M^{3/4+o(1)}}Q .\qquad (5)
```

证明时记 $`K(a,l)=\sum_{x\bmod M}^* e((a\bar x+lx)/M)`$。由正交性，$`\sum_{a,l}|K(a,l)|^4`$ 是 $`M^2`$ 乘以满足以下同余式的单位四元组个数

```math
 x+y=z+w,\qquad \bar x+\bar y=\bar z+\bar w .
```

消去 $`w`$，得到 $`M\mid(x+y)(x-z)(z-y)`$。三个因子的值给定后，$`2x`$ 确定，故每个三元组至多两个原像。积被 $`M`$ 整除的三元组至多 $`M^2\tau(M)^2`$ 个，因为可分解 $`M=r_1r_2r_3`$ 使每个 $`r_i`$ 整除相应坐标。将 $`x`$ 乘以单位，同一和出现在至少 $`\varphi(M)/(l,M)`$ 个参数对上。于是

```math
 |K(a,l)|\le M^{3/4+o(1)}(l,M)^{1/4}.
```

对区间作有限 Fourier 展开。零频用 Ramanujan 和，其他频率用上式及 $`\sum_{1\le l\le M}(l,M)^{1/4}/l\ll M^{o(1)}`$，得到 (5)。

由于 $`M\ll n^{23/20}`$，(5) 第二项至多 $`n^{-7/80+o(1)}`$，而分部求和后所乘系数的绝对值总和至多 $`n^{2\epsilon+o(1)}`$。第一项不宜逐项估计。由 $`(c,c')=1`$，

```math
 \frac{(M,bj)}M\le\frac{(c,bk)}c\frac{(c',bk')}{c'}.
```

该式包括 $`j=0`$。对 $`X>0`$，展开公因子得 $`\sum_{0<|k|\le X}(c,bk)\ll X\tau(c)(c,b)`$。固定 $`g`$，连同 $`f(d)T/d`$，单侧贡献至多

```math
 \frac{n^{\epsilon+o(1)}}g\sum_{c>D_0/g}\frac{(c,b)}{c^2}
 \ll n^{\epsilon+o(1)}\min(1/g,1/D_0).
```

这里把公因子按 $`b`$ 的约数求和。两侧相乘再求和于 $`g`$，得到 $`n^{2\epsilon+o(1)}/D_0`$。取任意小的 $`\epsilon`$，连同大约数段的平方，证明 (4)。

## 5. 额外一列与端点

令 $`d_r=D(r)`$，$`e_v`$ 表示坐标向量，$`A_q(v)_{rs}=B_q[m;vr/s]`$。由 (4) 和 Markov 不等式，除第 1 节所述比例的模数外，所有 $`O(H^3)`$ 个矩阵元都在 $`n^{-1/100}`$ 精度内。设 $`v=m+a`$、$`r=m+c`$、$`s=m+b'`$，当 $`vr/s=u`$ 为整数时，

```math
 k=u-(m+a+c-b'),\qquad
 (m+b')k=(a-b')(c-b').\qquad (6)
```

$`k=0`$ 给出两种解。$`r=s`$ 时输出 $`v`$，$`v=s`$ 时输出 $`r`$。扣掉交点的重复计数便是

```math
 d_v\,\mathrm{Id}+(d-d_v e_v)e_v^{\mathsf T}.
```

若 $`k`$ 为奇数，输出为奇数，非零卷积的一端只能是 2 的幂，故 $`D(u)\ll H^3/n`$。对 (1) 所需的 $`v=m`$，非零偶数 $`k`$ 只有一种情况。事实上 $`t^2\le m`$，而 $`b'^2-b'c`$ 介于 $`-t^2`$ 与 $`2t^2`$ 之间，故 $`k=2`$。若 $`|b'|\le t/2`$，右端至多 $`3t^2/4`$。若 $`b'=t`$，左端已超过 $`2t^2`$。所以 $`b'=-t`$，此时 $`c\le t/2`$ 也不够，只能 $`c=t`$。代回得到 $`m=t^2+t`$。于是逐项有

```math
 A_q(m)=d_0\,\mathrm{Id}+(d-d_0 e_m)e_m^{\mathsf T}
 +\mathbf1_{m=t^2+t}D(m+2t+2)e_{m+t}e_{m-t}^{\mathsf T}
 +O(n^{-1/100}).
```

取中心元、中心列在 $`U`$ 上的平均、中心行在 $`U`$ 上的平均及 $`U\times U`$ 上的平均，依次得到 (1)。在第三式中使用共轭，不能交换行列。对于 $`v\ne m`$，(4) 和 (6) 仍适用，未将其他整除解强行归入中心端点。

## 6. 核验范围

[ShiftRatio.lean](../lean/ShiftRatio.lean) 在 [009](009-marks.md) 的 Lean 环境中严格通过，公理不超出标准三项。

| 定理 | 已核验的内容 |
| --- | --- |
| BOC.ShiftRatio.divide | 整数等式与 (6) 的等价性 |
| BOC.ShiftRatio.endpoint | 在列出的步长范围与间隔下，中心的非零偶数解唯一 |
| BOC.ShiftRatio.fourth | 消去第四个单位后的多项式分解 |
| BOC.ShiftRatio.masks | 分离实虚部及展开平方的实代数恒等式 |

均方、特征和、四次矩计数及其合并为纸面推导。下一步检验能否把 (2) 的负偏差限制到极少一部分乘积特征上。原题的逐点下界仍未得到。
