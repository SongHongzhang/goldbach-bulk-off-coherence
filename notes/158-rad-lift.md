# 158 · 只取指定导子的本原特征

2026-12-14 · [题面](../README.md) · [Lean](../lean/RadLift.lean)

前两篇在每个模数下取几乎全部特征。这里可以指定一个导子，只用该导子的本原特征。代价是截高增至对数量级，归一化后要累加更多项。以下恢复配对的公式无需 GRH。

## 1. 一个本原正交恒等式

令 $`H=\log n`$，$`v=n,n\pm2^j`$ 沿用 [156](156-three-heat.md)。任选平方自由数 $`r\le v^2`$，使 $`\mathrm{rad}(v)\mid r`$，其中 $`\mathrm{rad}(v)`$ 为所有不同素因子的乘积。例如可取 $`r=\mathrm{rad}(v)M`$，其中 $`M\le v`$ 平方自由且与 $`v`$ 互素。令 $`N=vr`$。若 $`(lm,N)=1`$ 且 $`0<l+m<2v`$，则

```math
 \sum_{\chi\bmod N}^{*}\chi(-1)\chi(l)\overline{\chi(m)}
 =\sum_{\substack{d\mid N\\ d\mid l+m}}\varphi(d)\mu(N/d)
 =\mu(r)\varphi(v)\mathbf1_{l+m=v}.\qquad (1)
```

星号表示本原。第一步对所有特征的正交式按导子分组，再作 Möbius 反演。第二步用到 $`N/d`$ 若平方自由就整除 $`r`$，所以 $`v\mid d`$。范围内只能有 $`d=l+m=v`$。若任一端非单位，左端为零。

## 2. 消去平凡零点

取 [157](157-skew-pair.md) 的 $`p,q_{9/4}`$，将其中均匀变量的个数参数改成 $`\lceil100H\rceil`$。取 $`A=v^{1/100}`$，$`Tf(x)=f(Ax)`$。对这两个窗分别施加同一算子，所得记为 $`f,g`$。

```math
 \mathcal D=(1-T)^2\prod_{k=1}^4(1-A^{-k}T),\qquad
 D(s)=(1-A^{-s})^2\prod_{k=1}^4(1-A^{-k-s}).
```

两窗都在零附近消失，且支撑上端没有增加。其 Mellin 变换分别为

```math
 F(s)=D(s)\,\frac{\mathbb E(1/2+U)^s}{s},\qquad
 G(s)=(B^s-B^{1-s})F(s),\qquad B=9/4 .
```

先在 $`\Re s>0`$ 积分，再作整函数延拓。$`D`$ 在零处的二重零点抵消分母后还留一个零点。故两变换在 $`0,-1,-2,-3,-4`$ 均为零。

写 $`S_\chi(w)=v^{-1/2}\sum_{l\ge1}\Lambda(l)\chi(l)w(l/v)`$。由 (1)，

```math
 \frac{\mu(r)}{\varphi(v)}
 \sum_{\chi\bmod N}^{*}\chi(-1)\,
 2\Re\big(S_\chi(f)\overline{S_\chi(g)}\big)
 =R_w(v)/n+O(v^{-1/100}H^2).\qquad (2)
```

确实，窗的上端和严格小于 2。只需在 $`l+m=v`$ 上检查。两端都超过 $`2v/A`$ 时 (1) 中的配对权由 157 仍恰为 1。其余至多 $`O(v/A)`$ 对，窗一致有界。非单位素数只能来自 $`N`$ 的 $`O(H)`$ 个素因子，素数幂、原截断及分母的改动另花 $`O(H^3/\sqrt n)`$。

## 3. 不假定零点在临界线

令 $`\rho`$ 遍历本原特征 $`\chi`$ 的非平凡零点，保留重数。取足够大的绝对常数 $`C`$，定义

```math
 U_\chi=\sum_{|\Im\rho|\le CH}v^{\rho-1/2}F(\rho),\qquad
 V_\chi=\sum_{|\Im\rho|\le CH}v^{\rho-1/2}G(\rho).
```

有 $`S_\chi(f)=-U_\chi+O(v^{-4})`$，$`S_\chi(g)=-V_\chi+O(v^{-4})`$。以下核对误差。

* 将 $`-(L'/L)(s,\chi)v^{s-1/2}F(s)`$ 的积分从实部 2 移至 $`-9/2`$。本原且 $`N>1`$，没有主特征。由 [NIST DLMF 25.15 的函数方程与零点公式](https://dlmf.nist.gov/25.15)，负半平面经过的零点只在上述整数处，均不贡献留数。在左线上由函数方程、Stirling 公式及反射侧绝对收敛得 $`L'/L\ll H+\log(2+|t|)`$。
* 沿用 [058](058-density-fourier.md) 的圆盘论证，以 $`2+\mathrm i t`$ 为中心，各半径改用 11、10、9、8。最外盘内 $`\log|L|\ll H+\log(2+|t|)`$ 作为上界。实部至少 $`1/4`$ 时用周期前缀和及分部求和，其余用函数方程反射，Gamma 比只损失固定幂。于是每单位高度的零点数及内盘对数导数展开余项均为 $`O(H+\log(2+|t|))`$。在正负高度绝对值 $`[v^4,v^4+1]`$ 各避开零点纵坐标的 $`H^{-2}`$ 邻域，横边对数导数为 $`O(H^3)`$。
* 在这条竖带内 $`|D(s)|\ll A^{27}`$。当 $`|t|\ge10`$ 时，157 第 3 节的逐次积分仍给出 $`|F|+|G|\ll A^{27}(1+|t|)^{-2}`$，在 $`|t|\ge CH`$ 还可乘 $`4^{-\lceil100H\rceil}`$。此处 $`|s+j|\ge |t|`$。有界高度直接用期望式和 $`|1-A^{-s}|\le |s|\log A\max(1,A^{-\Re s})`$ 处理零附近。故左线积分 $`\ll v^{-5} A^{27} H^2`$。横边、右线尾及高零点贡献均为 $`O(v^{-5})`$，高零点只用 $`|v^{\rho-1/2}|\le\sqrt v`$。

由平凡估计 $`|S_\chi|\ll\sqrt v H`$，而 $`\varphi(N)/\varphi(v)\le r\le v^2`$。所以将 (2) 的两端换成零点和，额外误差至多 $`O(v^{-3/2}H)`$。得到

```math
 \boxed{\displaystyle
 \frac{R_w(v)}n=
 \frac{\mu(r)}{2\varphi(v)}
 \sum_{\chi\bmod vr}^{*}\chi(-1)
 \left(|U_\chi+V_\chi|^2-|U_\chi-V_\chi|^2\right)
 +O(v^{-1/100}H^2).}
```

## 4. 归约的边界

不同 $`r`$ 给出互不相交的导子族，公式对每个 $`r`$ 成立。这里没有主特征极点，需另扣 $`T(v)`$。若再假定 Dirichlet GRH，157 的同高消去恢复，且可按 [139](139-local-root.md) 保留正修正。无需 GRH 的部分仅为配对表示，不能从中直接推出次弧下界。

[RadLift.lean](../lean/RadLift.lean) 在 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.RadLift.support、unique、isolate、sign 核验 Möbius 和的约数限制、求和与符号，cancel、balance 核验消零因子及误差代数。特征正交、移线及渐近公式均为纸面。原题未证。
