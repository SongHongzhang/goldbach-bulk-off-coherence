# 160 · 解析乘子需要多宽的过渡区

2026-12-14 · [题面](../README.md) · [Lean](../lean/StripGate.lean)

[159](159-soft-cut.md) 把大导子的零点高度降至 $`O(\log\log n)`$。这里单独求出解析乘子从接近 1 到接近 0 所需的最短距离。结论不依赖 GRH。

取固定 $`a,B,d>0`$，$`H=\log n,\ h=\log H,\ \kappa=\pi/(2a)`$。在 $`|\Re s|\le a`$ 的闭竖带上，要求 $`M`$ 连续、内部解析且模一致有界。对 $`s=\sigma+\mathrm i t`$，要求

```math
 |1-M(s)|\le H^{-B}\quad (|t|\le t_0),\qquad
 |M(s)|\le e^{-H^d}\quad (|t|\ge T).
```

这里 $`t_0\ge0`$ 可随 $`H`$ 改变。每个这样的族都满足

```math
 \boxed{\displaystyle T-t_0\ge\frac{2a}{\pi}(d h+\log h)-O(1).}
```

反过来可取 $`M(0)=1`$，满足同样的要求且差距只有 $`O(1)`$。常数可依赖于固定参数，下界还可依赖于所给的一致模上界。

## 1. 两段各自付出的宽度

旋转为 $`z=-\mathrm i s`$，令 $`m(z)=M(\mathrm i z)`$。在半带 $`\Re z\ge0,\ |\Im z|\le a`$ 内，若解析函数 $`f`$ 连续至边界，$`|f|\le K`$ 且左边界 $`|f|\le e^{-D}`$，其中 $`K\ge1,D>0`$，则

```math
 |f(x)|\le K\exp(-D e^{-\kappa x})\qquad(x\ge0).
```

对 $`f(z)\exp(D e^{-\kappa z})`$ 用矩形最大模原理即可。上下边界的指数因子模为 1，左边界乘积模至多 1，右边界移向无穷时上界趋于 $`K`$。

取 $`K\ge2`$ 同时控制 $`m,1-m`$。在 $`[t_0,T]`$ 上取 $`|m(x)|=1/2`$ 的一点，则 $`|1-m(x)|\ge1/2`$。从 $`t_0`$ 向右对 $`1-m`$、从 $`T`$ 向左对 $`m`$ 应用半带界，得到

```math
 Bh\,e^{-\kappa(x-t_0)}\le\log(2K),\qquad
 H^d e^{-\kappa(T-x)}\le\log(2K).
```

取对数相加即得下界。第一段给出 $`\log h`$ 这一项。

## 2. 衰减速度不同的两端

仍在横带内工作。令

```math
 R(z)=\frac{e^{\kappa z}}{1+e^{\kappa z}},\qquad
 W(z)=\frac{e^{\kappa z}}{(1+e^{\kappa z})^2}.
```

置 $`w=e^{\kappa z}`$，则 $`\Re w\ge0`$，所以

```math
 \Re R(z)=\frac{\Re w+|w|^2}{|1+w|^2}\ge0,\qquad
 |W(z)|\le e^{-\kappa|\Re z|}.
```

当 $`\Re z\ge0`$ 时还满足 $`\Re R(z)\ge1/2`$。以下令

```math
 u=\kappa^{-1}\log h,\qquad v=\kappa^{-1}d h,\qquad
 F(z)=W(z)\exp\!\left(-4H^d R(z-v)-4Bh R(-z-u)\right).
```

有 $`|F|\le |W|`$。当 $`\Re z\ge v`$ 时界中可多乘 $`e^{-2H^d}`$，当 $`\Re z\le-u`$ 时则可多乘 $`e^{-2Bh}`$。同时 $`I=\int_{\mathbb R}F(x)\,dx\asymp1`$。在实轴上 $`F>0`$，在 $`[-1,1]`$ 上由 $`R(y)\le e^{\kappa y}`$ 知指数中的两项都有界。

取解析阶跃

```math
 P(z)=I^{-1}\int_0^\infty F(z+t)\,dt .
```

由一致可积的衰减，它连续至边界、内部解析且一致有界。把实轴积分平移至任一水平线，竖边积分趋于零，因此 $`1-P(z)=I^{-1}\int_0^\infty F(z-t)\,dt`$。于是

```math
 |P(z)|\ll e^{-2H^d}\quad(\Re z\ge v),\qquad
 |1-P(z)|\ll e^{-2Bh}\quad(\Re z\le-u).
```

## 3. 接合并归一化

令 $`c=t_0+u`$，取

```math
 m(z)=\frac{P(z-c)P(-z-c)}{P(-c)^2},\qquad M(s)=m(-\mathrm i s).
```

分母为 $`1+O(e^{-2Bh})`$。当 $`|\Re z|\le t_0`$ 时，两因子都接近 1。当 $`|\Re z|\ge c+v`$ 时，一个因子已进入右尾，另一个一致有界。故充分大时所有要求成立，取 $`T=t_0+u+v`$ 即可。这个乘子是偶函数，保持实窗的共轭对称性。

例如 [159](159-soft-cut.md) 可取 $`a=10,\ B=100,\ d=2,\ t_0=C_0 h`$，直接用本构造替换其中的乘子。下界只针对满竖带上一致逼近的要求。它不排除在实际的带符号零点和上再省高度，也未控制第 159 篇的奇偶差。

[StripGate.lean](../lean/StripGate.lean) 在 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.StripGate.denom、half、right、decay 核验右半平面内的有理式界，distance、width 核验两次取对数及宽度合并，assemble 核验近似因子的乘积。半带最大模、积分构造及其应用均为纸面。原题未证。
