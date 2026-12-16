# 461 · 同一整矩阵的高度与全部二进尺度精确同向

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightHeron.lean)

[460](460-height-jacana.md) 的相位扭转给出带小误差的高度公式，局部另用指数平方和。这次用二值分层和共同重排，将两者都改成精确的仿射式。固定右表与左表的大小，改变左侧命中位置时，**每个正尺度**的二进局部值随高度严格递增。

## 1. 只有两种列

沿用 [450](450-height-dipper.md) 的 $`R,x_i,z_i,d,N,D`$。将候选数补至最近的不小于原数的二幂 $`m`$，新增候选取 $`x_i=z_i=0`$，写 $`Z=\sum_{i=1}^m z_i`$。给每个候选列出 $`2N`$ 个符号 $`\epsilon_i`$，其中正号 $`N+z_i`$ 个，负号 $`N-z_i`$ 个，按此顺序逐层取用。平均为 $`z_i/N`$。

将候选和包号都用 $`\mathbb F_m`$ 编号。每一层用全部 $`g:i\mapsto a i+b`$，$`a\ne0`$，把候选的行列一同送到包 $`g(i)`$。记该族为 $`\mathcal A`$，大小 $`m(m-1)`$。一个候选均匀落在每个包，两个不同候选均匀落在每个有序异包对，因为两点像唯一确定 $`a,b`$。

用 [457](457-height-skylark.md) 的核，改取 $`M=2`$，$`Q`$ 为大于 $`4m`$ 的最小的 15 的奇倍数。$`\eta=e(1/(2Q)),\gamma=-1,\xi=\gamma/\eta`$。取 $`U=(1-\eta)^{-2}, E=1-\eta^2`$。两者均是全局单位，后者因为 $`Q`$ 至少有两个不同素因子，按 [459 第 2 节](459-height-loon.md) 对阶为 3 和 5 的两个根用几何和。

令 $`\omega=\sqrt{-7},\ \alpha=(1+\omega)/2,\ \beta=(1-\omega)/2`$。在 460 的单块中取根次数一、$`C=4,c=2,V=1`$，将 $`z_i`$ 换成 $`\epsilon_i`$。具体为

```math
 \begin{aligned}
 a_h&=(0,x_i,1,1-x_i),& v_j&=(2+\epsilon_i,2+\epsilon_i,1-\epsilon_i,1-\epsilon_i),\\ s_j&=(1,1,-1,-1),& v^0_j&=(2,2,1,1).
 \end{aligned}
```

包外填充 $`(a,v,v^0,s)=(0,2,2,1)`$。$`b_h`$ 在活动的第二、四行取一，其余取 $`E`$。单块为

```math
 T=U\,\mathrm{diag}(b_h\alpha^{a_h}\beta^{1-a_h})\,B\,
 \mathrm{diag}(\omega R(v_j)-4s_jR(v_j^0)),\qquad R(v)=\alpha^v\beta^{3-v}.
```

令 $`G`$ 为 $`\mathbb Q(\eta,\omega)`$ 的 Galois 群。对两端取直和，包含全部层、全部 $`g`$ 和每块的全部共轭。所得 $`Y`$ 为整矩阵，每个块位移秩一，总阶数 $`2N|\mathcal A||G|Q=O(Nm^4)`$。

## 2. 局部值不需要取导数

二进处按 460 第 4 节，全部指数为零至四的整数。几何值是矩阵阶数的对数。把两腿放在距离一，令 $`s=2^{-\lambda}`$，$`\lambda>0`$。按[两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，写 $`P_{\lambda,2}`$ 为二进值。未活动时每包两对指数都是 $`1,3`$。活动时后一对在正层变成 $`0,4`$，负层变成 $`2,2`$。合计正负活动数为 $`Nd+D,Nd-D`$。故

```math
 \boxed{\frac{\exp P_{\lambda,2}(Y)}{|\mathcal A||G|}
 =2N[2m(s+s^3)+(Q-4m)s^2]+(Nd+D)A+(Nd-D)B_0,} \qquad (1)
```

其中 $`A=1+s^4-s-s^3,\ B_0=2s^2-s-s^3`$，斜率 $`A-B_0=(1-s^2)^2>0`$。对固定右表，改变左表不影响任何奇有限处的 Smith 指数，因为所有行因子在这些地方都是单位。

## 3. 错配的确切系数

记 $`\rho_\sigma=|\sigma U|^2/\sum_\tau|\tau U|^2`$，$`e_0=\sum_\sigma\rho_\sigma|\sigma E|^2`$。令 $`H_a`$ 为包 $`a`$ 的第二、四行，$`J_b`$ 为包 $`b`$ 的四列。定义与输入无关的权

```math
 W_{ab}=\frac12\sum_{\sigma\in G}\rho_\sigma(1-|\sigma E|^2)
   \sum_{h\in H_a,j\in J_b}\frac{|\sigma B_{hj}|^2}{Q^2},
 \qquad p=\frac1m\sum_a W_{aa},\qquad u=\frac1m\sum_{a,b}W_{ab}.
```

权未必逐项为正。令 $`P=16Q^2\cdot 2N|\mathcal A|\sum_{\sigma}|\sigma U|^2`$。则

```math
 \boxed{\frac{\exp(2h_\infty(Y))}{P}
 =23\{Qe_0+2d(1-e_0)\}
 +\frac{14}N\left(4e_0 Z+2pD+2\frac{u-p}{m-1}(dZ-D)\right).} \qquad (2)
```

事实上每个包内的列测试恰为 $`|\omega(\alpha/\beta)^{s_j\epsilon_i}-4s_j|^2=23+14\epsilon_i`$，填充为 23。先令每行都带 $`E`$，由列质量和为一得到 $`4e_0 Z`$。再按活动行补上差额。相同候选的平均权为 $`p`$，不同候选为 $`(u-p)/(m-1)`$，异候选乘积和为 $`dZ-D`$。直和的每个嵌入都给相同范数。

## 4. 斜率不会消失

行质量给 $`u\le1`$。按 459 的估计，$`e_0\ll Q^{-2}`$。在 $`\sigma\eta=\eta^{\pm1}`$ 的两类嵌入，前一列的质量至少 $`4/\pi^2`$。它们合计所占 $`\rho`$ 权重大于 $`7/10`$，因为其余类与这两类之比至多

```math
 (\pi/2)^4\sum_{j\ge3}j^{-4}\le 16\cdot 2/81< 3/7.
```

这里将首项单列，其余用积分，且所有本原根的嵌入重数相同。因此 $`p\ge(7/10)(4/\pi^2)-e_0\ge1/10`$ 对充分大 $`n`$ 成立。于是 $`(mp-u)/(m-1)\ge1/20`$。两式的常数和斜率均可由单端数据及核预先计算。

把 (1) 或 (2) 右端的 $`D`$ 换成 $`N(\Delta M_{\rm arc}-n/2304)/H^2`$，证明相应左端至少为替换后的值就足够。两项条件等价，都未证。下一步核同时比较中有限处总损失和方向的关系，特别是去掉由行列式和阶数带来的共同项后还余多少。

Lean 核验两层计数、列测试、背景、混合式、异项求和、斜率与局部增量。数域、重排、整块、全嵌入平均及判据为纸面结果。
