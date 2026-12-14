# 166 · 同时满足两项傅里叶估计的周期排列

2026-12-15 · [题面](../README.md) · [Lean](../lean/APPeriod.lean)

[165](165-ap-wave.md) 排除了 [164](164-ap-model.md) 在长段上的一种两值排列。这里给出另一种排列。它允许少量子段出现较大的偏差，同时控制所有子段上的和。取 $`H=\log X,\ h=\log H,\ k=\log h,\ t=\log k`$。对

```math
 H^2 h\le B_0\le H^6/h^{18}
```

和任意固定 $`c>1`$，仍能在 164 的模型中实现

```math
 t\left(\frac{ht}{C_*k}\frac GB-1\right)\longrightarrow c ,
 \qquad C_*=\frac{1/1152}{6e^\gamma}.
```

此外，在模型定义域内的每个全偶等差段 $`v_i`$ 上，长度记为 $`N_0`$，有

```math
 \left|\sum_i E(v_i)\right|=o(H^2),\qquad
 \left\|\sum_i E(v_i)e(i\theta)\right\|_1=o(H),\qquad
 \left\|\sum_i E(v_i)e(i\theta)\right\|_\infty=o(H^2)\sqrt{N_0}.
 \qquad (1)
```

允许加一致有界且总变差一致有界的权。因而 [137](137-short-grid.md) 的两项傅里叶估计和均方都成立。这里仅检查数值约束。真实配对必须来自同一个素数列，下面没有实现这个条件。

## 1. 让不同余类选不同的平移

沿用 164 的 $`D,I,B,U,a_0`$。其中 $`I=D\mathbb Z\cap(X,2X]`$，$`B=|I|\asymp B_0`$，$`U\asymp ht/k`$，$`a_0=\epsilon+t^{-2}`$。在 $`I`$ 外置 $`E=0`$。在 $`I`$ 内用从零开始的指标 $`i`$。取二的幂 $`Q\le B^{1/3}<2Q`$，$`P=Q^2`$。再取二的幂 $`m=2^u\asymp U^2`$，于是 $`m\mid Q`$。令

```math
 \rho=\frac1m\left\lceil\frac{ma_0}{U+a_0}\right\rceil,\qquad
 a'=\frac{U\rho}{1-\rho}=a_0+O(1/U).
```

给每个 $`j\bmod Q`$ 选一个 $`x_j\bmod m`$，取

```math
 E_i=(U+a')\left(
 \mathbf1_{(i+x_{i\bmod Q}P/m)\bmod P\,<\,\rho P}-\rho\right).
 \qquad (2)
```

余数取最小非负代表，故两值为 $`U,-a'`$。用 164 的真实主弧和截平误差预算，仍在该文所用的 Dirichlet GRH 条件下，达标恰好对应高值。因为 $`a'\ge a_0`$，低值侧还有原来的严格余量。

先看第二个界 (1)，这一步对每种平移选择都成立。周期 $`P`$ 上初段指标减去 $`\rho`$ 的归一化傅里叶系数记为 $`c_\nu`$。几何求和给出

```math
 c_\nu=0\quad(m\mid\nu),\qquad
 |c_\nu|\ll 1/|\nu|\quad(0<|\nu|\le P/2).
```

因而 (2) 除去 $`U+a'`$ 后是下列函数以 $`c_\nu`$ 为系数的和

```math
 e(\nu i/P) A_\nu(i\bmod Q),\qquad A_\nu(j)=e(\nu x_j/m).
```

展开 $`A_\nu`$ 的 $`Q`$ 点离散傅里叶级数。由 Parseval 和 Cauchy，归一化系数的绝对值和至多 $`\sqrt Q`$。故 (2) 所有系数的绝对值和至多 $`O(U\sqrt Q\log(2B))`$。外部等差段与 $`I`$ 的交在两边的指标中各是一条等差段，长度至多 $`B`$。每个纯频率在交上只给出平移和整数伸缩后的 Dirichlet 核，积分范数 $`O(\log(2B))`$。加权时用分部求和。因此

```math
 \left\|\sum_i E(v_i)e(i\theta)\right\|_1
 \ll U\sqrt Q\log^2(2B)\ll Ht/k=o(H).
```

## 2. 哪一项几何和最危险

写 $`Z=\log(2B)`$。给定指标公差 $`1\le r\le B`$，令

```math
 d=(r,Q),\quad s=r/d,\quad N=Q/d,\quad w=\max(1,s/Q).
```

先设 $`d<Q`$，则 $`s`$ 奇。在指标 $`i=j_0+dz`$ 上将 $`A_\nu`$ 按 $`z\bmod N`$ 展开，$`0\le j_0<d`$。对每个 $`0<\nu\le P/2,\ m\nmid\nu`$，取离 $`\nu s/Q`$ 最近的整数 $`\ell`$，令

```math
 g=(\nu,\ell),\quad b=\nu/g,\quad a=\ell/g,\qquad
 v=bs-aQ,\qquad k_0\equiv-\ell s^{-1}\pmod N .
```

有 $`0<g|v|\le Q/2`$，因为 $`Q\nmid\nu`$ 且 $`s`$ 奇。几何和的频率为 $`(\nu s/Q+ks)/N`$。当 $`k`$ 遍历模 $`N`$ 的剩余类，这些频率在圆上等间距。$`k=k_0`$ 的一项离整数最近，距离为 $`g|v|/(QN)`$。其余各项即使用系数绝对值至多 1，几何和的模长之和也仅 $`O(N\log(2N))`$。

为处理最近这项，要求各个 $`x_j`$ 同时满足

```math
 F=\sum_{z\bmod N} A_\nu(j_0+dz)e(-k_0 z/N),
 \qquad T=\min\{\sqrt N,\sqrt{bgw|v|}\},
```

```math
 |F|\ll Z^{7/2}T.\qquad (3)
```

这里 $`F`$ 未除以 $`N`$。要求遍及所有上述公差、频率及余类。

## 3. 逐位同时控制这些和

固定 $`d,j_0`$，称 (3) 中每个要求为一行。对于 $`1\le L<\sqrt N`$，满足 $`T\le L`$ 的行至多 $`O(L^2 Z^3)`$。事实上，按二进区间把 $`b,g,w,|v|`$ 分到下端点为 $`D_1,G,W,V`$ 的组，必有 $`D_1GWV\le L^2`$。固定 $`b`$，在 $`s<2WQ`$ 中需有 $`bs\bmod Q`$ 离零的距离非零且至多 $`2V`$。若 $`h_0=(b,Q)`$，可取的非零余数至多 $`O(V/h_0)`$ 个，每个在一个周期有 $`h_0`$ 个原像。故 $`s`$ 仅有 $`O(WV)`$ 种。给定 $`b,g,s`$ 后该行已定。每组至多 $`O(D_1GWV)`$ 行，先按 $`V`$ 求几何和，再计另外三组尺度即可。

按从低到高的次序选择 $`x_j`$ 的二进制位。令 $`p=u-v_2(\nu)`$。加入 $`2^{p-1}`$ 使 $`A_\nu(j)`$ 变号，更高位不影响它。因此只在第 $`p`$ 位处理该频率。这时低位已知，同一批行中的变量都是同一组正负号。拆实部、虚部并加相反数，各行系数绝对值不超过 1。

从零向量出发，逐阶段把坐标固定在 $`\pm1`$。某阶段尚有 $`M_0`$ 个活动坐标，记每个模 $`d`$ 的类中活动数为 $`n_{d,j_0}`$。取 $`K=CZ^4`$。本阶段中，若

```math
 n_{d,j_0}>K T^2,
```

要求该行保持不变。此时 $`T<\sqrt N`$，用刚才的计数，每个类至多有 $`O(n_{d,j_0}Z^3/K)`$ 条此类约束。对每个 $`d`$ 活动数之和为 $`M_0`$，而 $`Q`$ 只有 $`O(Z)`$ 个约数。选足够大的 $`C`$，共至多 $`M_0/8`$ 条约束。

其余行除以各自的 $`T`$ 后，在活动坐标上的平方范数至多 $`K`$。按 [164 第 3 节](164-ap-model.md) 在盒与约束的交上取 $`\lambda=\sqrt{Z/K}`$。以 $`y_0`$ 为阶段起点、$`r`$ 遍历归一化的剩余行，使下式最小

```math
 \lambda^{-1}\log\sum_r\exp(\lambda\langle r,y-y_0\rangle)
 -\frac{4\lambda K}{M_0}\|y\|^2.
```

行总数至多是 $`B`$ 的固定次幂。若过半坐标仍在内部，则可行方向维数超过 $`3M_0/8`$，正项的二阶导数迹至多 $`\lambda K`$，负项每个单位方向给 $`-8\lambda K/M_0`$，矛盾。每阶段至少固定一半，归一化的行变化至多 $`O(\sqrt{KZ})`$。没有剩余行时可加一条零行。总计 $`O(Z)`$ 个阶段得到 (3)。每行只需在一位上计误差。

## 4. 共振项按既约分数合并

任一非单点子段的项数至多 $`O(Q^3/r)=O(NQ^2/s)`$。结合几何和界，最近项乘上 $`|c_\nu|`$ 后至多

```math
 \ll \frac{|F|}{N\nu}\min\left(\frac{NQ^2}s,\frac{NQ}{g|v|}\right)
 = \frac{Q|F|}{\nu\max(w,g|v|)} .
```

这里及下文先除去 $`U+a'`$。对固定公差和固定既约 $`a/b`$，$`v=bs-aQ`$ 不变。用 (3) 对可能的倍数 $`g`$ 求和，除去 $`QZ^{7/2}`$ 后至多

```math
 \ll\min\left\{\frac1{\sqrt b},\frac{\sqrt N}{b|v|}\right\}.
```

第一项用

```math
 \sqrt{\frac{w|v|}{b}}\sum_{g\ge1}
 \frac{g^{-1/2}}{\max(w,g|v|)}\ll\frac1{\sqrt b},
```

在 $`g=w/|v|`$ 处分开即可。第二项直接求 $`\sum g^{-2}`$。

再按 $`D_1\le b<2D_1,\ V\le |v|<2V`$ 分组。不同既约分数间距至少 $`1/(4D_1^2)`$，均距 $`s/Q`$ 至多 $`2V/(D_1 Q)`$。故组内至多 $`O(1+D_1V/Q)`$ 个。若 $`D_1V\le Q`$，每组用第一项得 $`O(D_1^{-1/2})`$，合计 $`O(Z)`$。否则用第二项得每组 $`O(\sqrt N/Q)`$，合计 $`O(Z^2/\sqrt Q)`$。这样最近项总计 $`O(QZ^{9/2})`$，其余项共 $`O(NZ^2)`$。负频率用共轭处理。

还需处理 $`d=Q`$。此时 $`A_\nu`$ 在整条子段上恒定。非共振几何和模长至多 $`Q`$。共振条件 $`Q\mid\nu s`$ 使相应 $`|c_\nu|`$ 的和至多 $`O((Q,s)Z/Q)`$，乘以长度 $`O(Q^2/s)`$ 后至多 $`O(QZ)`$。

## 5. 核对尺度和达标比例

还原 $`U+a'`$ 后，任一等差子段都满足

```math
 \left|\sum E_i\right|\ll UQZ^{9/2}
 \ll H^2\,\frac{t}{k\sqrt h}=o(H^2).
```

单点、空集也显然满足。取交集得 (1) 的第一式，再按 [165 式 (1)](165-ap-wave.md) 得第三式。分部求和可引入所说的权。取无权情形用 Parseval 即得平方和 $`o(H^3)\sqrt{N_0}`$。

在整个 $`I`$ 上，高值比例为 $`\rho+o(H^2/(BU))`$。由于 $`B\gg H^2h`$，$`\rho=a_0/(U+a_0)+O(1/U^2)`$，两处误差都为 $`o(1/(Ut))`$。代回 164 第 4 节即得开头的极限。[163](163-ap-gain.md) 的前两项常数因而仍可匹配。尚未得到真实素数的逐点估计。

[APPeriod.lean](../lean/APPeriod.lean) 在 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.APPeriod.mean、flip、phase 核对偏置、位翻转和几何相位，packing、row 核对分数间距和行范数，twoBounds、largeBox、smallBox 核对分组代数。选择平移的存在性、傅里叶估计与渐近结论仍为纸面证明。
