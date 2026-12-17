# 672 · 奇数代入逐项截平，常数精度的临界宽度

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightPukeko.lean)

沿用 [671](671-height-wrybill.md) 的记号，设 $`S=\mathfrak S(n)`$。对奇数 $`b>L`$ 有

```math
 E_b(n):=\lambda(A+bD-\nu_5(P(5^b)))=
 \lambda\sum_{i\in I}(k_i-b)_+. \qquad (1)
```

事实上由 671 式 (1)，要取到最低赋值必须对全部 $`k_i>b`$ 的奇点做相邻换位。没有等号情形。这些位置均满足 $`B(i)>0`$ 且右端为长素数，因其他类至多给 $`o(L)`$。故仍在内部且按公差二只有单点与双点段。各段二或三种选择都可用，符号相同。最低项合并后不进位，证明 (1)。

取 $`0\le w\le H/8`$，$`b`$ 为离 $`2L(H-1/V)(H-w)/H_0^2`$ 最近的奇数，等距任选。记

```math
 W=\sqrt{H/(hV)}\asymp H^{2/3}/h^{3/2}.
```

**结论。** 一致有 $`E_b(n)\ll SVw^2/H+o(1)`$。任意固定 $`c>0`$，当 $`w\ge cW`$ 时，在第 2 节模数 $`Q`$ 的倍数中，正比例中心满足 $`E_b(n)\gg hVw^2/H`$。所以归一误差在整个二进区间一致趋零当且仅当 $`w=o(W)`$。此结论只针对上述奇数代入。

## 1. 余因子上筛

在长素端去掉舍入，正部函数总误差 $`O(n\lambda)=o(1)`$。每处归一贡献成为

```math
 \frac{H-1/V}{n}(B(i)-F(i)-H+w)_+ .
```

因移位平均 $`F\ge0`$，单标记 $`i=pt`$ 必须有 $`\log p>H-w`$ 才有贡献。故 $`z< t\le2e^w`$ 且 $`t`$ 粗。区间非空时，由欧拉乘积和 Mertens 估计

```math
 \sum_{z< t\le2e^w}R(t)/t\le
 \prod_{z< l\le2e^w,\ l\ {\rm prime}}(1-1/l)^{-1}\ll Vw .
```

按 [659 第 1 节](659-height-leafbird.md) 逐个 $`t`$ 筛 $`p,n-tp`$ 同素得 $`O(XS/(tH^2))`$ 处。每处至多 $`H(w+\log2)/n`$，得所需上界。

双标记写 $`i=tpq`$。用 [657 第 2 节](657-height-coquette.md) 的 $`U_0=C h\log z`$，有 $`t\le2e^{2U_0}`$、$`Y< p\le2X/Y`$、$`tp\le2X/Y`$。固定粗数 $`tp`$ 筛 $`q,n-tpq`$ 同素。因 $`\sum_p1/p\ll U_0/H`$、$`\sum_t1/t\ll U_0`$，命中至多 $`O(XS U_0^2/H^3)`$ 处。即使每处付 $`O(H^2/n)`$，总共也只有 $`O(S U_0^2/H)=o(1)`$，这里 $`S\ll h`$。

## 2. 让余因子承担同余

取 [657 第 1 节](657-height-coquette.md) 的固定覆盖余类 $`a\bmod m`$，令

```math
 Q=\mathrm{lcm}\left(m,\prod_{l\le H^{1/5},\ l\ {\rm prime}} l\right).
```

则 $`Q/\varphi(Q)\asymp h`$，$`\log Q=O(H^{1/5})`$。遍取 $`e^{w/4}\le T\le e^{w/2}`$ 中的二次幂。独立选素数

```math
 0.60X/T< p< 0.65X/T,\qquad
 0.60X< y< 0.70X,\quad y\equiv-a\bmod m .
```

固定模数素数定理给 $`\gg X^2/(TH^2)`$ 对。对每对取

```math
 T< t< 1.1T,\qquad R(t)=1,\qquad t\equiv-y/p\bmod Q .
```

两素数均大于 $`Q`$。对不整除 $`Q`$ 的小素数用 [575](575-height-auklet.md) 的奇偶层容斥，在指定余类内主密度为 $`VQ/\varphi(Q)`$。层数取足够大的常数乘 $`h`$，由阶乘尾界得相对小量。因 $`\log Q+h\log z=o(w)`$，取整费用 $`z^{O(h)}`$ 可吸收。因此每对给 $`\gg TV/\varphi(Q)`$ 个余因子。

置 $`i=pt,\ n=i+y`$，则 $`X\le n< 2X`$、$`Q\mid n`$。由 $`i\equiv a\bmod m`$，正负全部移位被筛去，$`F(i)=0`$。又 $`1< t< Y< p`$，故 $`B(i)=\log p\ge H-w/2-O(1)`$。每处贡献 $`\gg Hw/X`$，舍入不影响此界。给定 $`n,i`$ 可恢复唯一大素因子、余因子、区间及右素数，没有重数。

对 $`\gg w`$ 个区间相加，再除以 $`Q`$ 的倍数个数，平均归一损失至少

```math
 \gg\frac QX\, w\,\frac{X^2V}{H^2\varphi(Q)}\,\frac{Hw}X
 \gg hVw^2/H.
```

第 1 节给同阶上界，主量至少为 $`c^2`$，故有正比例达到固定倍的下界。这是稀疏子列中的正比例。

**下一步。** 对同一个多项式检查有理或代数代入，同时考虑临界进位、普通大小与清分母。读取未知数仍未给出独立上界。

Lean 核截平、奇偶、舍入传递及计数尺度。匹配、筛和极值为纸面证明。
