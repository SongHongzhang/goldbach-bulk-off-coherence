# 127 · 对正谱或负谱单独开平滑窗口

2026-12-14 · [题面](../README.md) · [复预解式](126-ray-variation.md) · [命中位](125-spectral-shift.md) · [Lean](../lean/SmoothWindow.lean)

设 $`T\ge2`$，实函数 $`g`$ 在 $`|x|\le T`$ 为零，属于 $`C^4(\mathbb R)`$，并且

```math
 |g^{(j)}(x)|\le |x|^{1-j}\quad(x\ne0,\ 0\le j\le4).
```

允许只取正谱或只取负谱，不要求紧支撑。取 $`A=-B`$ 的实正交特征基，写 $`\lambda_i,v_i,K_{ij}`$ 为特征值、向量和矩阵在该基中的数据。这里 $`K`$ 是 126 的无双命中部分。记 $`g^{[1]}(a,b)`$ 为一阶差商，重合时取导数。对所有充分大的偶数和每个固定 $`0<\epsilon<1`$ 有纸面公式

```math
 \begin{aligned}
 \Lambda(g)&=[g(HF)]-[g(-K_c)]-[g(HC)]\\[3pt]
 &=\sum_{i,j} K_{ij}v_i v_j g^{[1]}(\lambda_i,\lambda_j)
 +O_\epsilon(T^{-1+\epsilon}).\qquad (1)
 \end{aligned}
```

对同一个 $`n`$，所有窗口都用同一个 $`K`$。上式双和的**逐项绝对值之和**至多为

```math
 C\min(1,S_T/T),\qquad
 S_T=\prod_{\substack{p\mid n\\p\le\min(Q,e^T)}}(1-1/p)^{-1}.\qquad (2)
```

特别地，若 $`T`$ 趋于无穷且 $`S_T=o(T)`$，高谱的全部此类窗口都可同时扣除。充分大的素因子不进入这个判据。

## 1. 重新估计端点误差

记 $`r=|z|\ge1,\ \eta=|\Im z|/r`$。先将 [126 式 (3)](126-ray-variation.md) 的余项加强到

```math
 |\mathcal E(z)|\ll_\epsilon\eta^{-3}r^{-1+\epsilon}.\qquad (3)
```

沿用该篇的 $`E,E_0,b,b',\delta,f,q,P`$。由 [121 式 (1)](121-shift-tail.md)，$`\|E\|\ll_\epsilon Y^{-1+\epsilon}`$，乘上 $`\|f\|\ll\eta^{-1}\min(1,Y/r)`$ 即够。二次残差、双命中部分、端点平方项、截平项已经满足 (3)，因为 $`h,Y\ll\log H`$。只剩 $`2\delta^{\mathsf T}Gb+\delta^{\mathsf T}G\delta`$。

由 [111 式 (1)](111-arc-degree.md)，在赋予每个素数质量 $`H/n`$ 的测度下，$`\sqrt{n/H}\,G_su`$ 和移位度数的每个固定偶次矩有界。配对端点集的质量为 $`O(h/H)`$。对 $`K_c u`$ 用 111 第 2 节的单次公式取移位零。端点上 $`n-x`$ 是大于 $`Q`$ 的素数，故 $`|g_q(x,n)|\le1/\varphi(q)`$，求和至多 $`C Y`$。由 Hölder，对任意固定 $`\alpha>0`$ 有

```math
 \|PGu\|+\|PDu\|\ll_\alpha H^{-1/2+\alpha}.
```

同时 $`b=u-Jf`$，$`\|GJf\|\ll h\eta^{-1}\min(1,Y/r)`$。对主弧差用 [106](106-critical-band.md) 的范数，对真实移位用 [119 式 (6)](119-uniform-shift.md) 及 116 式 (2)，注意 $`\|(A+z)^{-1}v\|\le1/(r\eta)`$。因 $`\delta=P\delta`$ 且

```math
 \|\delta\|\ll\sqrt{h/H}\,\eta^{-1}\min(1,H/r),
```

把 $`PGu`$ 与 $`GJf`$ 分开代入即得交叉项的 (3) 界，取 $`\alpha=\epsilon/2`$。例如后一项使用 $`h\sqrt{h/H}\min(1,Y/r)\le hY\sqrt{h/H}/r\ll 1/r`$。

对于平方项，主弧差至多 $`C h\|\delta\|^2`$。由 [124 第 2 节](124-direct-arc.md) 的逐点界及 $`0\le Cu\le3Pu`$，

```math
 |\delta|\ll\sqrt Y\,\eta^{-1}\min(1,H/r)Pu .
```

由 $`D`$ 逐项非负，$`|\delta^{\mathsf T}D\delta|`$ 至多为 $`C Y\eta^{-2}\min(1,H/r)^2\|Pu\|\|PDu\|`$。这就证明了 (3)。

## 2. 从复参数回到实函数

先设 $`g`$ 支持在 $`U\le |x|\le4U`$，$`U\ge1`$，容许导数界多一个固定常数。写 $`w=x+iy`$，取光滑截断 $`\chi`$ 支持于 $`[-1,1]`$，在原点附近等于 1。定义

```math
 F(w)=\chi(y/U)\sum_{j=0}^3\frac{(iy)^j}{j!}g^{(j)}(x),
 \qquad \bar\partial=(\partial_x+i\partial_y)/2 .
```

相邻项消去后 $`|\bar\partial F(w)|\ll (|y|/U)^3`$，截断的导数只在 $`|y|\asymp U`$ 出现。对实数 $`a`$，在平面挖去 $`a`$ 的小圆盘后应用 Green 公式，小圆周给出

```math
 g(a)=\frac1\pi\int_{\mathbb C}\frac{\bar\partial F(w)}{a-w}\,d x\,d y,\qquad
 \frac1{a-w}=-\frac{(-w)a/(a-w)+w}{w^2}.
```

在 $`a=0`$ 处取值和求导，得到 $`\bar\partial F`$ 乘 $`1/w,1/w^2`$ 的积分均为零。因此把 126 式 (3) 的 $`D(-w)`$ 乘 $`-\bar\partial F(w)/(\pi w^2)`$ 积分时，左端为 $`\Lambda(g)`$，右端的常数全部消去。乘子 $`(-w)a/(a-w)`$ 在两个特征值上的一阶差商恰为 $`Q_i Q_j`$，这里 $`Q_i=(-w)/(\lambda_i-w)`$。故得到 (1) 的双和。重合时可以先取差商再令两点靠近，因为两个分母的代价至多为 $`|y|^{-2}`$。

在延拓的支撑上，$`|w|\asymp U`$，$`|\bar\partial F|\ll\eta^3`$。故 (3) 乘上积分权后的总误差为 $`O_\epsilon(U^{-1+\epsilon})`$。一般的 $`g`$ 用光滑二进分割，取 $`U=T/2,T,2T,\ldots`$，各段保持相同导数界乘绝对常数。有限维谱只有有限个窗口有贡献，余项按几何级数求和，得到 (1)。

## 3. 高谱投影与首次命中

写 $`P_T=\mathbf1_{|A|\ge T}`$ 为正交谱投影。证明

```math
 \|P_Tv\|+\|P_TK\|_{\rm HS}\ll\min(1,\sqrt{S_T/T}).\qquad (4)
```

在 125 的命中位空间，用 $`E_z`$ 表示所有 $`\log p\le z`$ 的位均未命中，$`1\le z\le \min(Y,T)`$。将压缩前的无双命中核记为 $`K_0`$。由 Mertens 乘积，$`\mu(E_z)\ll S_T/z`$，故常数函数 $`v`$ 在此集上的二范数至多 $`C\sqrt{S_T/z}`$。下面证明同样有

```math
 \|\mathbf1_{E_z}K_0\|_{\rm HS}\ll\sqrt{S_T/z} .\qquad (5)
```

由 [122 第 1 节](122-compact-shift.md) 的正支配，只需估计预测核。固定移位 $`s`$，使用 121 的局部因子 $`a_p`$ 和 $`V(s)`$。在 $`p\nmid n`$ 时记 $`m=p-2`$。除去 $`a_p`$ 后，若 $`p\nmid n-s`$，局部概率表中两端分别单独命中的概率均为 $`d`$，其余的概率为 $`1-2d`$。此处 $`p\mid n+s`$ 时 $`d=1/(m+1)`$，否则 $`d=1/m`$。限制第一端未命中后，局部核的平方积分为

```math
 (1-2d)^2(1+1/m)^2+d^2(m+1)^2/m
 =1-1/m+O(m^{-2}).
```

这等于未命中概率 $`m/(m+1)`$ 乘 $`1+O(m^{-2})`$。若 $`p\mid n-s`$，仅剩两端都未命中的原子，平方积分为 $`(1-1/m^2)^2`$，至多为 $`m/(m+1)`$ 乘 $`(1-1/p)^{-2}`$。没有施加 $`E_z`$ 限制的各位照 122 第 2 节估计。取乘积再开平方，固定移位的上界是 $`C V(s)\sqrt{\mu(E_z)}`$，平均即得 (5)。

把系数空间等距嵌入位空间，$`P_T`$ 在正交补上取零。由 126 第 1 节的单素数界及并集界，

```math
 \|\mathbf1_{E_z^c} P_T\|
 \le \frac C T\left(\sum_{2< p\le e^z}
 \frac{(1+\log p)^2}{p-1}\right)^{1/2}\ll z/T.
```

这里用 $`\|A^{-1}P_T\|\le1/T`$，逆只取在高谱上，末步用 Chebyshev 界分部求和。自 $`z=1`$ 起加倍至 $`Z=\min(Y,T)`$，末步截到 $`Z`$。在每层 $`E_z\setminus E_{\min(2z,Z)}`$，将投影的伴随界与 (5) 相乘，得到至多 $`C(z/T)\sqrt{S_T/z}`$。这同时适用于常数向量与核，核的右端压缩只会缩小范数。首层之前没有命中，最后 $`E_Z`$ 用 $`C\sqrt{S_T/Z}`$。因 $`\|A\|\ll Y`$，投影非零时 $`Z\gg T`$。合并各层及平凡界即得 (4)。

最后，差商模长至多 1，非零时至少一个特征值的绝对值达到 $`T`$。限制第一指标后用 Cauchy 得 $`\|P_T K\|_{\rm HS}\|P_Tv\|`$，第二指标相同，故 (4) 推出 (2)。

## 4. 核验范围

[SmoothWindow.lean](../lean/SmoothWindow.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.SmoothWindow.kernel、diagonal、taylor 核对预解式转换、重合差商及延拓中的抵消，ordinary、exceptional、localHS 核对局部平方积分和限定首指标的有限求和界。复积分、筛法和算子公式为纸面推导。

(1) 没有规定低谱的符号。当许多小素数整除 $`n`$ 时，(2) 也允许常数大小的高谱贡献。下一步考察这种情形下，有向误差是否由少数特殊的位原子决定。
