# 222 · 实际筛后列在平方根附近留下正投影

2026-12-16 · [题面](../README.md) · [短模投影](221-farey-cut.md) · [Lean](../lean/RoughProjection.lean)

沿用 [217](217-ternary-pair.md) 的全部参数及 [221](221-farey-cut.md) 的实际区间 $`I`$。在单端满足 217 的粗性、平方自由、下端点与除数带条件时取 $`f(x)=C(x)\mathrm{rep}_3(B(x))=-\lambda(x)C(x)`$，其余取零。即使与 $`G=2P-W`$ 的反射自相关只差 $`o(n)`$，这两列在短除数空间的表现也不同。以下证明

```math
 \boxed{\|\Pi_{U_{\{0\}}} f\|_2^2\gg n.} \qquad (1)
```

这里 $`U_{\{0\}}`$ 只用 217 的短粗除数列。由 221 式 (1)，结论对 $`f-G`$ 也成立。

## 1. 一个分母段

固定 $`0<\alpha<\beta<1`$ 及大常数 $`L\ge4`$，与题面移位数无关。记 $`u(t)=\log t/\log Z`$。令 $`\mathcal Q`$ 由所有满足以下条件的平方自由数构成，

```math
 \alpha\le u(\sqrt n/q)\le\beta,\qquad P^-(q)>Z^L .
```

这些数都小于 $`D`$，因为 $`\delta v=o(1)`$。取实测试列

```math
 T(x)=\sum_{q\in\mathcal Q}\frac{\lambda(q)}q c_q(x)
 =\sum_{q\in\mathcal Q}\sum_{r\mid q,\ r\mid x}\lambda(r)\frac rq .
```

令 $`M=e^{-\gamma}(\beta-\alpha)/L`$。下面给出比 (1) 更具体的估计，$`A>0`$ 任意固定，

```math
 \frac{\|T\|_2^2}n=M+o(1),\qquad
 \frac{\langle f,T\rangle}n
 = M\left(2-e^{-\gamma}(\alpha+\beta)\right)+O_A(L^{-A})+o(1).
 \qquad (2)
```

常数可依赖 $`\alpha,\beta`$，末项对固定 $`L`$ 取极限。第一个等式由 221 第 1 节，平方和归一后为 $`(1+o(1))\sum_{q\in\mathcal Q}\varphi(q)/q^2`$。这里 $`\varphi(q)/q=1+o(1)`$ 一致。对任意固定子段 $`[a,b]\subseteq[\alpha,\beta]`$，相应的 $`1/q`$ 总和为 $`e^{-\gamma}(b-a)/L+o(1)`$。这是 [202 第 2 节](202-sieve-end.md) 的单端分组筛，筛限 $`Z^L`$，首阶 $`2\lfloor v/(40L)\rfloor`$，取整误差 $`O(n^{1/5})`$，再分部求和。平方因子由 $`\sum_{p>Z^L}1/p^2`$ 加取整控制。此论证也允许对 $`u(\sqrt n/q)`$ 乘连续权。第二个等式一经证明，先固定充分大的 $`L`$，再令 $`n`$ 趋于无穷，用 $`T\in U_{\{0\}}`$ 与 Cauchy 即得 (1)。

## 2. 粗数上的 Liouville 和

以下粗数无不超过 $`Z`$ 的素因子。记 $`S(X)=\sum_{m\le X}^{\rm rough}\lambda(m)`$。对 $`Z^2\le X\le 2n`$ 有

```math
 |S(X)|\ll_A\frac X{\log Z}(1+u(X))^{-A}. \qquad (3)
```

给出所需一致性的证明。先记 $`\Psi(X)`$ 为仅含不超过 $`Z`$ 的素因子的正整数个数。对 $`1\le X\le2n`$ 有 $`\Psi(X)\ll_A X(1+u(X))^{-A}`$。对整数 $`A`$ 归纳，在 $`X\ge Z`$ 用

```math
 \Psi(X)\log X=\int_1^X\Psi(t)\frac{dt}t+
 \sum_{p\le Z,\ j\ge1}(\log p)\Psi(X/p^j).
```

积分和高次幂项均为 $`O(X)`$。一次项由上一级及 $`\sum_{p\le Z}\log p/p\ll\log Z`$ 估计，因 $`u(X/p)\ge u(X)-1`$，除以 $`\log X`$ 后提升一次。用到 $`v^A=o(\log Z)`$。

普通 $`\sum_{m\le Y}\lambda(m)/m`$ 是 $`O_N((1+\log Y)^{-N})`$，由 [016 第 3 节](016-paired.md) 的 Möbius 和与平方数卷积即得。粗数上的 Liouville 系数为普通 Liouville 系数与平方自由的 $`Z`$ 光滑数指示函数的卷积。因此

```math
 J(X)=\sum_{m\le X}^{\rm rough}\lambda(m)/m
 \ll_A(1+u(X))^{-A}.
```

确实，对光滑因子 $`a\ge\sqrt X`$ 按 $`\log(X/a)`$ 的单位段求和，用 $`\Psi`$ 界，每段倒数和 $`\ll_A(1+u(X))^{-A}`$，再乘可和的对数衰减。其余用普通和的高次衰减。

由一维上筛，$`Y\ge Z`$ 时粗数个数 $`\ll Y/\log Z`$，只筛到 $`Z^{1/10}`$ 即可。把上述对数恒等式改用于 $`S`$，一次项为

```math
 -\sum_{Z< p\le X}(\log p)S(X/p)
 =-X J(X/Z)+ Z S(X/Z)+O_N(X\log X/(\log Z)^N).
```

这是交换求和后对素数用素数定理的任意对数节省形式。积分至多 $`O(X/\log Z)`$，高次幂至多 $`O(X\log Z/Z)`$。再用 $`Z|S(X/Z)|\ll X/\log Z`$，除以 $`\log X`$ 得 (3)。

## 3. 提取主项

先在 $`I'=I\cap[n/H^{40},\infty)`$ 中仅留粗性，用 $`-\lambda C`$ 计算内积。由第 1 节展开式，$`|T(x)|\ll v\tau(x)`$，对 $`r\mid x`$ 后的 $`k=q/r`$ 用粗数倒数和即可。平方自由失败行数 $`O(n/Z+\sqrt n)`$，故由固定次除数矩可忽略。在除数带内写 $`x=de`$，$`D< d\le\sqrt{2n}`$，两因子都是大于 1 的粗数。对 $`Y\le 2n`$，

```math
 \sum_{1< m\le Y}^{\rm rough}\tau(m)^2\ll Yv^5/H.
```

提取一个最大素因子后，对固定余因子 $`a`$ 用 $`O(Y/(a\log Z))`$ 个素数及 $`\tau(ap)^2\le4\tau(a)^2`$，再用粗数欧拉乘积即可。故坏带对内积的贡献 $`\ll Hv\cdot n(v^5/H)^2(1+\delta H)=o(n)`$。

固定 $`q=kr`$。在 $`r\mid x`$ 时按 $`g=(d,r)`$ 拆开 $`C`$ 中的平方自由除数，写 $`d=gb`$，$`x=rbc`$。由于 $`\lambda`$ 完全乘法，乘测试系数中的 $`\lambda(r)`$ 后得到

```math
 -\sum_{g\mid r}\mu(g)
 \sum_{\substack{b\le D/g,\ (b,r)=1\\ b\ {\rm rough}}}
 \mu^2(b)(H-2\log(gb))
 \sum_{c\in I'/(rb)}^{\rm rough}\lambda(c).
 \qquad (4)
```

先取 $`k=g=1`$，令 $`y=x/q`$。可略去 $`(q,y)>1`$ 及 $`y`$ 不平方自由的情形，按上面平方失败行的同一估计即可。此时 $`y>D`$，任何真因子至多 $`2\sqrt n Z^{\beta-1}< D`$。所以每个 $`y`$ 在 (4) 中的贡献为

```math
 -\lambda(y)\sum_{\substack{b\mid y\\b< y}}\mu(b)(H-2\log b)
 = H-2\log y + 2P(y).
```

记 $`s_q=u(\sqrt n/q)`$。由素数定理，最后一项总贡献为 $`(2+o(1))n/q`$。在这个区间 $`H-2\log y=-2s_q\log Z+O(h)`$。由第 1 节的分组筛把 $`L`$ 换成 1，粗数个数为 $`(e^{-\gamma}+o(1))n/(q\log Z)`$。这给出 $`(2-2e^{-\gamma}s_q+o(1))n/q`$。对 $`q`$ 求和便得 (2) 的主项。

## 4. 其余因子

若 $`kg>1`$，则 $`u(kg)\ge L`$。令 $`t=u(D/(gb))`$，则 $`c`$ 区间的两个端点的 $`u`$ 值均至少为 $`u(kg)+t+\alpha/2`$。而 $`H-2\log(gb)\ll(1+t)\log Z`$。由 (3)，(4) 中固定 $`g`$ 的贡献绝对值至多

```math
 \ll_N\frac nr\sum_{b\le D/g}^{\rm rough}
 \frac{1+t}{b(1+u(kg)+t)^N}
 \ll_N\frac nr(1+u(kg))^{2-N}.
```

这里按 $`t`$ 的单位段求和，每段粗数的倒数和一致有界。乘 $`r/q`$ 后写 $`q=kgm`$。固定 $`k,g`$，允许的 $`m`$ 落在 $`u`$ 长度小于 1 的区间，倒数和仍有界。对 $`k,g`$ 分别按 $`u/L`$ 的单位段求和，每段内不含小于等于 $`Z^L`$ 的素因子的数的倒数和也一致有界，使用第 2 节的一维上筛。两个段号至少一个为正，故合计 $`O_N(nL^{2-N})`$，取 $`N>A+4`$ 即可。

(1) 排除了仅凭 217 的配对误差把 221 的平方投影估计搬到实际列上。它没有给出该投影在反射后的贡献。下一步在 $`c_q(w-x)`$ 上测试，此时同一短除数与反射位置的相容性受 $`w`$ 约束。

[RoughProjection.lean](../lean/RoughProjection.lean) 按 [009](009-marks.md) 严格通过 7 条有限声明，限标准三公理。覆盖符号消去、真因子项的代数、主项正性与投影下界所需的有限 Cauchy 步骤。解析估计均为纸面证明。原命题待证。
