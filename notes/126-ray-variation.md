# 126 · 有向误差沿每条非实射线的总变差

2026-12-14 · [题面](../README.md) · [删去端点](124-direct-arc.md) · [绝对矩](125-spectral-shift.md) · [Lean](../lean/RayVariation.lean)

对实对称矩阵 $`X`$ 及非实数 $`z`$，记 $`W_X(z)=[zX(X+z)^{-1}]`$，取

```math
 D(z)=W_{HF}(z)-W_{-K_c}(z)-W_{HC}(z).
```

以下均为纸面结果。对所有充分大的偶数和 $`\eta=|\sin\theta|>0`$，有

```math
 \int_0^\infty\left|\frac{d}{dr}D(re^{i\theta})\right|\,dr\ll\eta^{-4}.\qquad (1)
```

特别地，取虚轴上的实部得到

```math
 \int_0^\infty\left|\frac{d}{dt}
 \left([w_t(HF)]+[w_t(K_c)]-\frac{t^2}{H^2+t^2}\frac{R_w(n)}n\right)\right|\,dt\ll1 .
```

这里 $`w_t(x)=t^2x/(x^2+t^2)`$。因而可在任意递增尺度列上把每段的有向变化分别取绝对值再相加。只对 124 的点态余项求导无法推出这个结论。

## 1. 把双命中限制写成算子界

沿用 125 的 $`H,h,Y,A=-B,v`$ 和 $`M=J^*G_sJ`$。将 $`T-N`$ 按没有双命中与至少一次双命中分开，压缩到 $`d\le Q`$ 后分别记为 $`K,R`$。两者均实对称。由 125 第 2 至 4 节，

```math
 M=K+R+E,\qquad
 \|K\|_{\rm HS}+\|R\|+\|RA\|\ll1,\qquad \|E\|\ll Y^{-1/2}.\qquad (2)
```

这里补证 $`RA`$ 的界。给定向量 $`a`$，把 $`Aa`$ 写成位空间函数 $`F_a`$。配对 $`d,pd`$ 后，由 [119 第 3 节](119-uniform-shift.md) 得

```math
 \|\mathbf1_{I_p=1} F_a\|_2\ll\frac{1+\log p}{\sqrt{p-1}}\|a\|.
```

用 125 第 4 节的并集界，$`\mathbb E_s\|\mathbf1_{U_s}F_a\|_2^2\ll\|a\|^2`$。对另一端取任意单位向量，先对两端函数取绝对值，估计上界为 $`C\mathbb E_s V(s)\|\mathbf1_{U_s}F_a\|_2\ll\|a\|`$。对 $`R`$ 本身直接用正支配和移位平均即可。

## 2. 远离实轴的二次式

令 $`r=|z|\ge1`$，取 $`q=z(A+z)^{-1}v,\ f=v-q`$。下证

```math
 \begin{aligned}
 D(z)&=D(\infty)+q^{\mathsf T}K q-v^{\mathsf T}K v+\mathcal E(z),\\[3pt]
 D(\infty)&=[G_s]+[E_0],\qquad
 |\mathcal E(z)|\ll \eta^{-3}r^{-1/3}.
 \end{aligned}\qquad (3)
```

$`E_0=HF-HC-G`$，$`\|E_0\|\ll1/H`$。与 125 相同，用普通转置。若 $`e=(X+z)b-zu`$，则精确恒等式为

```math
 W_X(z)=z\|u\|^2+b^{\mathsf T}(X+z)b-2z u^{\mathsf T}b
 - e^{\mathsf T}(X+z)^{-1}e .
```

取 $`b=Jq`$，用 $`\|(X+z)^{-1}\|\le1/(r\eta)`$ 和 $`\|Av\|\ll Y`$ 得

```math
 \|q\|\le1/\eta,\qquad \|f\|\ll\eta^{-1}\min(1,Y/r).
```

对于 $`X=-K_c,G`$，残差分别为 $`(XJ-JA)q`$，均为 $`O(1/\eta)`$。中心用 119 式 (3)，移位主弧用 124 第 1 节。真实移位项中 $`q=v-f`$，对 $`f=A(A+z)^{-1}v`$ 使用 119 式 (6) 及 [116 式 (2)](116-shift-basis.md)，只需要 $`\|f\|+\|(A+z)^{-1}v\|\ll1/\eta`$。这也给出 $`\|Gb\|\ll Y/\eta`$。

对 $`HF`$ 用 $`b'=b+\delta`$，其中

```math
 \delta=PJf-HC(HC+z)^{-1}Pu,\qquad P=C^2 .
```

由 [124 第 2 节](124-direct-arc.md) 的投影界和端点上 $`C`$ 的两个谱投影 $`(P\pm C)/2`$，

```math
 \|\delta\|\ll\sqrt{h/H}\,\eta^{-1}\min(1,H/r),\qquad
 \|G\delta\|\ll1/\eta .
```

新残差比 $`G`$ 的残差多出 $`zPJf+G\delta+E_0b'`$，由 $`r\|f\|\ll Y/\eta`$ 仍为 $`O(1/\eta)`$。因此所有二次余项合计 $`O(1/(r\eta^3))`$。

扣除 $`W_{HC}`$ 后，原端点的平方项留下 $`-z(PJf)^{\mathsf T}PJf`$。它的模至多 $`C(h/H)Y\eta^{-2}\min(1,Y/r)`$。把 $`G`$ 的输入从 $`b`$ 换到 $`b'`$ 的代价为 $`O(Y\sqrt{h/H}\,\eta^{-2}\min(1,H/r))`$，截平项扣除 $`[E_0]`$ 后也在此界内，因为 $`b'-u=\delta-Jf`$。用 $`Y\sqrt{h/H}\ll H^{-1/3}`$，合计至多 $`C\eta^{-2}r^{-1/3}`$。

剩下 $`q^{\mathsf T}M q`$。由于 $`Jv=u`$，常数部分为 $`v^{\mathsf T}M v=[G_s]`$。对 $`R,E`$ 两项用 (2) 得

```math
 \|R f\|\ll (r\eta)^{-1},\qquad
 \|E f\|\ll Y^{-1/2}\eta^{-1}\min(1,Y/r)\le r^{-1/2}/\eta .
```

与 $`q+v`$ 配对，得到 (3)。

## 3. 沿射线积分

在 $`0< r\le2`$ 上，任意实数 $`x`$ 都满足 $`|x/(x+z)|\le1/\eta`$。故 $`zx/(x+z)`$ 沿射线的导数模至多 $`\eta^{-2}`$，可直接积分。

在 $`r\ge2`$ 上，$`\mathcal E`$ 由 (3) 第一行定义，在以 $`z`$ 为中心、半径 $`r\eta/2`$ 的闭圆盘邻域全纯。盘中模长至少 $`r/2`$，角度的正弦绝对值至少 $`\eta/3`$。Cauchy 估计给出 $`|\mathcal E'(z)|\ll\eta^{-4}r^{-4/3}`$。

最后转到 $`A`$ 的实正交特征基，写 $`q_i=v_i Q_i,\ Q_i=z/(\lambda_i+z)`$。若 $`\lambda_i=0`$ 则 $`Q_i`$ 为常数。否则

```math
 \int_0^\infty|\partial_r Q_i|\,dr
 =\int_0^\infty\frac{|\lambda_i|\,dr}
 {(r+\lambda_i\cos\theta)^2+\lambda_i^2\sin^2\theta}
 \le\pi/\eta .
```

因此每个 $`Q_i Q_j`$ 的总变差至多 $`2\pi/\eta^2`$，再用 125 的 $`\sum |K_{ij}v_iv_j|\le\|K\|_{\rm HS}`$ 即得 (1)。

## 4. 核验范围与下一步

[RayVariation.lean](../lean/RayVariation.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.RayVariation.multiplier、difference、vary、split 核对预解式的取值和差商，endpoint、residual、realRay 核对端点扣除、双线性差和射线分母。积分、算子和复分析部分是纸面证明。

(3) 中的 $`Q_i Q_j`$ 正是函数 $`x\mapsto zx/(x+z)`$ 在 $`\lambda_i,\lambda_j`$ 上的一阶差商，重合时取导数。这提示可以把同一个矩阵 $`K`$ 用于更一般的平滑谱窗口。总变差界没有给出 $`D(\infty)`$ 的符号，题面的单侧下界仍待证明。
