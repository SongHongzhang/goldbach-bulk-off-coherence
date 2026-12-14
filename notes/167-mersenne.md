# 167 · 同时指定导子、奇偶性和特征在 2 处的值

2026-12-15 · [题面](../README.md) · [Lean](../lean/Mersenne.lean)

[162](162-common-prime.md) 用同一组特征恢复中心及移位，但要在分数集上减去和为 $`4v`$ 的一层。这里改用复合模的本原特征，可以删去这一层，还能任意指定 $`\chi(2)`$ 的一个允许值。配对公式无须 GRH。

## 1. 共用的特征集合

令 $`n`$ 为充分大的偶数，$`H=\log n,\ h=\log H`$。取奇素数 $`24\log_2 n<K<48\log_2 n`$，令

```math
 M=2^K-1,\qquad J=(K-1)/2,\qquad
 \alpha=\prod_{p\mid M}\left(1-\frac{\varphi(M/p)}{\varphi(M)}\right).
```

不要求 $`M`$ 为素数。每个素因子 $`p`$ 上 2 的阶恰为 $`K`$，故 $`p\ge 2K+1`$。于是 $`\omega(M)\ll H/h`$，$`\sum_{p\mid M}1/(p-1)\ll 1/h`$，$`\alpha=1+O(1/h)`$。按导子反演，本原特征数为 $`\alpha\varphi(M)`$。

给定 $`\sigma=\pm1,\ \zeta^K=1`$。记 $`\mathcal X`$ 为导子恰为 $`M`$、$`\chi(-1)=\sigma,\ \chi(2)=\zeta`$ 的特征。使用正权和

```math
 \mathcal L(f)=\frac{2K}{\alpha\varphi(M)}
       \sum_{\chi\in\mathcal X} f(\chi).
```

对每个偶数 $`|v-n|\le\sqrt n`$，定义

```math
 A_v=\{a/b:\ a,b\ge1,\ a+b=v,\ (a,b)=1,\ (ab,M)=1\},
 \qquad F_v(\chi)=\sum_{x\in A_v}\overline{\chi(x)} .
```

分数按有理数记，代入特征时分母取模逆。既约分子分母都为奇数。逆闭性使 $`F_v`$ 实值。另有 $`|A_v|=\varphi(v)(1+O(1/h))`$。事实上，对 $`p\mid M`$，若 $`p\mid v`$ 则无须删除。否则每个禁类 $`a\equiv 0,v\bmod p`$ 用容斥计数至多 $`\varphi(v)/p+O(2^{\omega(v)})`$。求和即得。

## 2. 投影后的小分数

对分子分母均与 $`M`$ 互素的正分数 $`x=l/m`$，设 $`l,m\le 3n^3`$。有

```math
 \mathcal L(\chi\mapsto\chi(x))=
 \sum_{j=-J}^J \zeta^{-j}\mathbf1_{2^j x=1}
 +O(n^{-4+o(1)}). \qquad (1)
```

右侧判定有理数相等。展开两个投影，使用 [158](158-rad-lift.md) 的本原正交式，得到

```math
 \frac1\alpha\sum_{j=-J}^J \zeta^{-j}
 \sum_{d\mid M}\mu(d)\frac{\varphi(M/d)}{\varphi(M)}
 \left(\mathbf1_{2^j x\equiv1\bmod M/d}
 +\sigma\mathbf1_{2^j x\equiv-1\bmod M/d}\right).
```

这里的幂和分数先用交叉相乘解释。若 $`d\le n^4`$，交叉相乘后两边之和至多 $`6n^3\sqrt{M+1}<M/d`$。故负号不可能，正号只能来自等式。其余 $`d`$ 的绝对权和至多

```math
 \sum_{\substack{d\mid M,\ d>n^4\\ \mu(d)\ne0}}
    \frac{M}{d\varphi(M)}
 \ll 2^{\omega(M)}n^{-4}.
```

把小除数的总权补回 $`\alpha`$，计入 $`K`$ 项，即得 (1)。

取 $`x=1`$ 得 $`\mathcal L(1)=1+O(n^{-4+o(1)})`$，所以每种指定都可实现。对 $`A_v`$ 中的分数以及两个集合的分数之比，奇性迫使等式只能出现在 $`j=0`$。从而

```math
 \mathcal L(F_v)=O(n^{-3+o(1)}),\qquad
 \mathcal L(F_u F_v)=\mathbf1_{u=v}|A_v|+O(n^{-2+o(1)}).
 \qquad (2)
```

这里对一个因子取共轭后展开，既约正分数唯一确定其和数。

## 3. 二幂平移的贡献

取 [162 第 2 节](162-common-prime.md) 的窗 $`f=\mathcal D w`$，以及用 [159](159-soft-cut.md) 解析乘子换窗后的 $`f_*`$。记

```math
 S_\chi(g)=n^{-1/2}\sum_{l\ge1}\Lambda(l)\chi(l)g(l/n).
```

下面证明

```math
 \mathcal L\big(F_v |S_\chi(f_*)|^2\big)=
 R_w(v)/n+O(H^{-78}). \qquad (3)
```

仍用题面同一组截断素数计 $`R_w`$。先把 $`l,m`$ 都限制到 $`n^2`$ 以内。换窗后 $`f_*(x)\ll(1+x)^{-10}`$，故单端尾和除以 $`\sqrt n`$ 后为 $`O(n^{-17/2}H)`$。计入另一端 $`O(\sqrt n H)`$、$`|F_v|\ll n`$ 及 (2) 前的总权仍可忽略。

展开后对每个单位对和每个 $`a/b\in A_v`$ 在 (1) 取 $`x=lb/(ma)`$。每个配对的系数误差为 $`O(n^{-3+o(1)})`$，连同两端权与归一化，累计 $`O(n^{-2+o(1)})`$。留下的正分数满足

```math
 2^j l/m=a/b.
```

* 若 $`j>0`$，因 $`a,b`$ 奇，$`m`$ 必偶。冯·曼戈尔特权非零要求 $`m=2^i`$。若 $`l`$ 也偶，既约奇分数只能为 1，与 $`v>2`$ 冲突。故 $`l`$ 奇，$`i=j`$，于是 $`b=1,\ l=v-1`$。每个 $`j`$ 至多一对。$`j<0`$ 交换两端，总代价 $`O(H^2/n)`$。
* 若 $`j=0`$，则 $`(l,m)=r(a,b)`$。在 $`f`$ 的支撑内 $`r=1,2`$，如 162。删去非单位素数只损失 $`O(H^3/n)`$，因为它们都整除 $`M`$。平方以上的素数幂、相等端点、短端伸缩及题面截断的代价仍为 $`O(n^{-1/100}H^2)`$。
* 把最后一项中的 $`f`$ 换回 $`f_*`$，每条射线上第 $`r`$ 项的两窗乘积变化为 $`O(H^{-80}r^{-10})`$，因为至少一端不小于 $`rv/2`$。每个 $`r`$ 至多 $`v`$ 对，求和并除以 $`n`$ 即为 $`O(H^{-78})`$。无穷窗的尾部已在前面单独计算。

这就证明了 (3)。关键是先对全族用本原正交，再估计换窗损失。

## 4. 同一张低零点表

沿用 162 的 $`U_\chi`$，即

```math
 U_\chi=\sum_{|\Im\rho|\le Ch}
 n^{\rho-1/2}\widehat w(\rho)D(\rho)M_*(\rho),
```

其中 $`M_*`$ 指 159 的解析乘子，非平凡零点计重数。由于 $`\log M=O(H)`$，158、159 的移线、单位高度零点数及截尾仍给 $`S_\chi(f_*)=-U_\chi+O(n^{-4})`$，且本原特征均非主。这里无须逐条累加未归一化的误差。由 (2) 及 Cauchy，$`\mathcal L(|F_v|)\ll\sqrt n`$。再用 $`S_\chi(f_*)\ll\sqrt n H`$，得到

```math
 \boxed{\displaystyle R_w(v)/n=\mathcal L(F_v|U_\chi|^2)+O(H^{-78}).}
```

令 $`D_0=(1-\tau)F_n-AF`$，其中 $`A`$ 是题面的对称移位平均。用 (2) 得到

```math
 \mathcal L(D_0^2)=(1-\tau)^2|A_n|
 +\frac1{4L^2}\sum_{j=1}^L\big(|A_{n-2^j}|+|A_{n+2^j}|\big)
 +O(n^{-2+o(1)}).
```

在 Dirichlet GRH 下，按 [139](139-local-root.md) 的正修正，若每个充分大偶数都能选取一组 $`K,\sigma,\zeta`$ 满足

```math
 \mathcal L(D_0|U_\chi|^2)\ge (1-\tau)T(n)-AT-1/1152,
```

就得到题面目标。这里 $`T`$ 仍为归一化有限主弧和。尚未证明这个有向不等式。指定特征值后恢复的算术量相同，选择不同的值本身不会提供固定大小的增益。

[Mersenne.lean](../lean/Mersenne.lean) 在 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.Mersenne.project、symmetric 核验投影几何和，oddPower、valuation、onlyEnd 核验奇数及二幂端点，noWrap、tail 核验同余提升和加权误差。完整本原正交、加权求和与移线仍为纸面。原题未证。
