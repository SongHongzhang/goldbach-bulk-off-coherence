# 119 · 对所有偶数分离平滑截断中的移位误差

2026-12-14 · [题面](../README.md) · [加权筛](116-shift-basis.md) · [离散矩阵](117-center-model.md) · [平滑截断](118-center-sign.md) · [Lean](../lean/UniformShift.lean)

记 $`H=\log n,\ h=\log H,\ Y=\log Q,\ S=\mathfrak S(n)`$。以 $`B`$ 表示 117 的实对称矩阵 $`B^*`$，以 $`v`$ 表示分母 1 的标准坐标向量。中心除数 $`a\mid n`$ 按 $`w(a)/W`$ 抽取。对与 $`n`$ 互素的平方自由数 $`d,e\le Q`$，有

```math
 m_d=S\prod_{p\mid d}\frac1{p-2},\qquad
 B_{ed}=\sqrt{m_e m_d}\,\Pr(aed\le Q).
```

令 $`w_t(x)=t^2 x/(x^2+t^2)`$。以下估计对所有充分大的偶数和 $`1\le t\le Y`$ 一致成立，

```math
 \begin{aligned}
 [w_t(G)]+\langle v,w_t(B)v\rangle
 &=[G_s]+O(\sqrt{S/t}),\\[3pt]
 [w_t(HF)]+[w_t(K_c)]
 &=[G_s]+O(\sqrt{S/t})+o(1).
 \end{aligned}\qquad (1)
```

第二行的中心项也可以换成第一行的离散项。这里 $`G=G_s-K_c`$，$`HF`$ 为题面矩阵。特别地，取 $`t=Y`$ 时只要 $`S=o(Y)`$，误差就趋于零。与 118 式 (2) 相比，本篇同时保留中心项，去掉了对 $`\Delta`$ 的限制。还有一致的绝对一阶矩比较

```math
 [|G|]=\langle v,|B|v\rangle+O(\log(2S)),\qquad
 [|K_c|]=\langle v,|B|v\rangle+O(\log(2S)).\qquad (2)
```

## 1. 先平均再估计行和

令 $`J`$ 的列为 $`u e_d`$，如 117。可以把该篇式 (3) 加强为

```math
 \|K_cJ-JB\|\ll1.\qquad (3)
```

所需的改动在 117 第 3 节。仍写 $`b(d)=\prod_{p\mid d}(1+p^{-1/4})`$。先不限制 $`d\le Q`$。对任意区间 $`I`$ 有

```math
 \sum_d m_d b(d)\Pr(\log(ad)\in I)\ll 1+|I|.\qquad (4)
```

不含 $`b(d)`$ 时直接取 117 式 (2) 的两个端点，包括闭端点时可以稍放大区间。含 $`b(d)`$ 时展开乘积。固定因子 $`g\mid d`$ 后去掉余因子的互素限制，平移区间并付出 $`g^{-1/4}m_g/S`$，这些系数总和有界。

在 117 第 2 节的连续核误差上，把 $`L^2`$ 范数放到 $`a`$ 的期望里面，行和估计仍保留这个期望。固定 $`d`$，用 Schur 权 $`\sqrt{m_d} b(d)`$。除去 $`\sqrt{m_d}`$ 后，第一项为

```math
 \sum_e m_e b(e)\mathbb E_a
 \mathbf1_{aed\le Q}\sqrt{aed/Q}\ll1 .
```

按 $`\log(ae)`$ 每段长 1 从端点往下分组，应用 (4) 即可。第二项来自 $`a[d,e]\le Q< aed`$，其中 $`[d,e]`$ 是最小公倍数。按 $`g=(d,e)`$ 写 $`e=ge'`$，则 $`Q/(dg)< ae'\le Q/d`$。再次用 (4)，这一项至多为

```math
 C\sum_{g\mid d}(m_g/S)b(g)(1+\log g)\ll b(d).
```

末步同 117。行列对称即得 (3)。从头到尾都未将 $`a`$ 固定后单独估计最坏的行和。

## 2. 在首列附近取平均

对任意 $`t\ge1`$，令 $`f=B(B+it)^{-1}v`$。证明

```math
 \|f\|\ll\min(1,\sqrt{S/t}). \qquad (5)
```

常数界直接由谱给出。若 $`t\ge Y`$，则 $`\|Bv\|^2\le S\sum m_d\ll SY`$，足够。对 $`1\le t\le Y`$，置

```math
 M_t=\sum_{\log d\le t}m_d,\qquad
 b'_d=\frac{\sqrt{S m_d}}{M_t}\mathbf1_{\log d\le t}.
```

由 117 式 (2) 和 $`a\ge1`$，$`M_t\ge t-O(1)`$，又 $`m_1=S\gg1`$，故 $`\|b'\|^2=S/M_t\ll S/t`$。每个坐标都有

```math
 0\le (B(v-b'))_e\le
 \sqrt{S m_e}\Pr(Y-t<\log(ae)\le Y).
```

将概率平方用概率控制，由 (4) 得 $`\|B(v-b')\|^2\ll St`$。对 $`b'`$ 直接用乘子上界 1，对差用 $`\|(B+it)^{-1}\|\le1/t`$，即得 (5)。

## 3. 筛权中的指定因子只平移一次

写 $`F_3(d)=\prod_{p\mid d}(1+24/p)`$。对任意复向量 $`y`$ 置 $`z=By`$，则

```math
 \sum_d F_3(d)|z_d|^2\ll\|z\|^2+\|y\|^2 .\qquad (6)
```

令 $`B_g`$ 为把 $`B`$ 中的条件换成 $`aged\le Q`$ 得到的矩阵。对 $`B-B_g`$ 按 $`\sqrt{m_d}`$ 作 Schur 检验，由 (4) 得

```math
 \|B-B_g\|\ll1+\log g.
```

若 $`d=gr`$，$`z_{gr}=\sqrt{m_g/S}\,(B_g y)_r`$。展开 $`F_3`$ 并延长对 $`r`$ 的求和，得到

```math
 \sum_d F_3(d)|z_d|^2\le
 \sum_g\frac{24^{\omega(g)}}g\frac{m_g}S\|B_g y\|^2,
```

其中 $`\omega(g)`$ 计不同素因子个数。系数乘上 $`(1+\log g)^2`$ 后仍可求和，由欧拉乘积即知。代入 $`\|B_g y\|\le\|z\|+C(1+\log g)\|y\|`$ 得 (6)。

现在取 $`y=(B+it)^{-1}v`$。由 (5)、(6) 和 116 式 (2) 取 $`j=1`$，再用 [113](113-arc-norm.md) 的 $`K_s`$ 范数，得

```math
 \|G_s J f\|\ll\min(1,\sqrt{S/t}).
```

常系数情形下 116 中的变差余项至多为 $`Q\exp(-ch^2\log h)\|f\|^2`$，可以吸收。将 $`B`$ 换成 $`-B`$ 时向量变为共轭，界不变。

## 4. 恢复一阶有向差

取 $`(X,A)=(G,-B)`$ 或 $`(K_c,B)`$。本节把 $`f`$ 记为 $`A(A+it)^{-1}v`$，置 $`g=X(X+it)^{-1}u`$、$`E= XJ-JA`$。由 (3)、上节及 [111](111-arc-degree.md) 的 $`\|G_su\|\ll1`$，有

```math
 \|Ev\|+\|Ef\|+\|E^*u\|\ll1,\qquad
 \|g-Jf\|\ll t^{-1}.
```

最后一项用 $`g-Jf=(X+it)^{-1}E(v-f)`$。因此 $`\|g\|\ll\min(1,\sqrt{S/t})`$。正如 118 第 4 节，

```math
 \begin{aligned}
 [w_t(X)]-\langle v,w_t(A)v\rangle
 &=\Re\langle u-\overline g,E(v-f)\rangle+O(t/H)\\[3pt]
 &=[X]-\langle v,Av\rangle+
 O\left(\min(1,\sqrt{S/t})+(t+Y)/H\right).
 \end{aligned}
```

这里用 $`J^*J=\mathrm{Id}+O(1/H)`$、$`\|A\|\le\sum m_d\ll Y`$ 和 $`Jv=u`$。由 115 第 4 节，$`[K_c]=B_{11}+O(S/Y)`$，而 $`S\ll Y`$。故在 $`1\le t\le Y`$ 上，取第一对算子得到 (1) 第一行。两式相加时两项离散量都精确抵消，给出

```math
 [w_t(G)]+[w_t(K_c)]=[G_s]+O(\min(1,\sqrt{S/t})+Y/H).
```

如 118 第 4 节，将 $`G`$ 换为 $`HF`$ 误差为 $`o(1)`$。这一步只用 110 的指数比较，和 $`\Delta`$ 无关。

对 (2)，在 $`t\ge1`$ 上有

```math
 \left|\|g\|^2-\|f\|^2\right|
 \ll t^{-1}\min(1,\sqrt{S/t})+H^{-1}\|f\|^2 .
```

第一项的积分为 $`O(\log(2S))`$，第二项的积分为 $`O(Y/H)`$。在 $`t<1`$ 上直接用常数界，再按 118 第 3 节积分即得 (2)。

## 5. 核验范围与缺口

[UniformShift.lean](../lean/UniformShift.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.UniformShift.translate 核验平移后二次型的合并，BOC.UniformShift.smooth 和 BOC.UniformShift.column 核验归一权与概率平方界，BOC.UniformShift.difference 和 BOC.UniformShift.rate 核验差值及误差预算。其余均为纸面推导。涉及移位的部分沿用 113 和 110 的 [Bourgain 子群估计](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3)。

(1) 使得不需要舍去任何偶数就能比较两个平滑量。但当 $`S`$ 与 $`Y`$ 同阶时，所给误差仍可为常数。即使误差趋零，仍须证明 $`R_w(n)/n-[K_c]+[G_s]`$ 满足题面的有向下界。
