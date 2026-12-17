# 587 · 每行素端误差与合数端误差互抵，混合项恢复为固定卷积

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightTuraco.lean)

[586](586-height-tropicbird.md) 的混合行仍带有随行号变化的截点。这里补回一块三角形，再把小素因子的贡献扣掉。得到两个固定卷积，全部使用合数端点。其中一个卷积的偏差恰好与素数端的偏差反向。

## 1. 端点函数

沿用 $`T=X^{0.513},\ Z=X^{0.0015}`$ 及 [575](575-height-auklet.md) 的记号。写 $`R_b`$ 为没有不超过 $`b`$ 的素因子的指示，$`R=R_z`$。令

```math
 F_p(x)=R(x)[p\mid x][x>p],\qquad F=\sum_{Y< p\le T}(\log p)F_p,
```
```math
 G(x)=R(x)\sum_{\substack{q>T,\ q\mid x\\ q< x}}\log q,\qquad
 G_*(x)=R_Z(x)G(x).
```

$`p,q`$ 均为素数。记 $`*`$ 为正整数加法卷积。令 $`P(y)=[y\text{ prime}]\log y`$，并置

```math
 L=v/T,\quad B_b(L)=\sum_{1< u\le L}R_b(u)(1/u-1/L),\quad
 c_p=\frac{vV\mathfrak S(v)}p,\quad \delta=\sum_{Y< p\le T}\frac{\log p}p .
```

**纸面定理。** 对每个实际偶数和 $`v`$，

```math
 \boxed{\sum_{Y< p\le T}(\log p)\left|
 (F_p*P)(v)-c_p+(F_p*G_*)(v)-c_p B_Z(L)\right|\ll XH^{-10}.} \qquad (1)
```

只在两种偏差相加以后逐行取绝对值。$`B_Z(L)\ll1`$ 由 586 第 4 节的调和和得到。

## 2. 先保留余因子一

取

```math
 D_T=\sum_{z< q\le T}\frac{\log q}{q-1},\qquad
 A_T(y)=R(y)\left(\log y-\sum_{\substack{z< q\le T\\q\mid y}}\log q\right).
```

在 $`y\le3X`$ 上，$`A_T`$ 与 $`P+G`$ 的绝对误差和为 $`O_A(XH^{-A})`$，任意固定 $`A>0`$。只需另计 $`y\le T`$ 的素数和某个大于 $`z`$ 的素数平方的倍数。在逐行卷积中，每个 $`x=v-y>0`$ 的 $`F(x)\ll H`$，所以替换仍然允许。

先证如下行公式，误差按 (1) 左边的方式累计，记作 $`\simeq`$。下列各式的累计误差为 $`O(XH^{-10})`$。

```math
 (F_p*A_T)(v)\simeq
 \frac{V\mathfrak S(v)}p\sum_{y< v}A_T(y)
 \simeq c_p V(\log v-1-D_T). \qquad (2)
```

说明第一和最后两项如何比较。对 $`R(x)R(y)`$ 使用 [576 第 1 节](576-height-fantail.md) 的相邻层。删去 $`x=p`$ 只花 $`O(TH^2)`$。带 $`\log y`$ 项依次逐余类积分，误差 $`O(X^{0.513+o(1)})`$，得 $`vV^2\mathfrak S(v)(\log v-1)/p`$ 的主项。对 $`q\mid y`$ 项，$`p=q`$ 的处理同 576，累计误差 $`O(XH^2/Y)`$。其余的密度为 $`V^2\mathfrak S(v)/(pq)`$，乘以积分长度 $`v`$。将 $`1/q`$ 换成 $`1/(q-1)`$ 只花任意对数小量。

这里需要核实两枚标记的计数误差，因为 $`q`$ 可以小于 $`Y`$。按 [584 第 2–4 节](584-height-sparrowhawk.md) 沿 $`x`$ 平滑并作 Poisson 求和。两端删去的短区间仍可按 $`x`$ 计费，因为 $`\sum_{q\mid y}\log q\le\log y`$。对 $`p\asymp P_0,q\asymp Q_0`$，若 $`P_0Q_0< X^{1-2\epsilon}`$，所有非零频可略。否则用 584 的参数，其中

```math
 s=\log_X(P_0Q_0)\le1.026,\qquad
 y_0=\log_X\max(P_0,Q_0)\le0.513.
```

当 $`s<1`$ 时仍用 $`K\ll dP_0 Q_0 X^\epsilon/X`$，若上端不足一便无此项。三线性界只看两长度之和与乘积，不需要固定哪边较长。于是两个指数都有严格余量。此处先对固定行系数求和再取对偶，同样允许各行误差取绝对值。

单独求 $`\sum A_T(y)`$，只剩一个粗数条件，逐项取整的总费用 $`X^{0.513+o(1)}`$，得到 $`v V(\log v-1-D_T)+O(XH^{-25})`$，即 (2) 中间项。这样计算可避免在两个不同截点的调和和中分别丢失常数。

## 3. 从合数端扣除一段

将 (2) 中间的和换回 $`P+G`$。按余因子 $`u`$ 分组，它等于

```math
 \sum_{u\le L}R(u)\sum_{T< q\le v/u}\log q
 +O(XH^{-25})
 =v(1-1/L+B_z(L))+O(XH^{-25}).
```

这里补回 $`y=v`$ 和 $`y\le T`$ 的素数可略。末式由素数定理带任意固定对数节省及调和和上界得到。特别是 $`u=1`$ 给 $`1-1/L`$，只把 $`1/L`$ 计入误差。

再把 586 式 (1) 的下限 $`Q_p`$ 改为 $`T`$。该证明中右端标记仍唯一，仍有 $`u\le3X^{0.487}`$，且 585 所需的长变量权无需按大素因子排序。素数分布估计的尺度仍至少 $`T`$。因此

```math
 (F_p*(G-G_*))(v)\simeq c_p(B_z(L)-B_Z(L)).
```

相减得 (1)。这一步既保留了余因子一，也保留了具有多个短素因子的余因子的真实重数。

## 4. 两个固定卷积

置 $`m_T(v)=V(\log v-1-D_T)-1`$。则

```math
 \boxed{\begin{aligned}
 E(v)&=(G*G)(v)+2(F*G_*)(v)-A_4(v)+O(XH^{-10}),\\ A_4(v)&=v\mathfrak S(v)\left(m_T(v)^2+V^2\kappa+2V\delta B_Z(v/T)\right).
 \end{aligned}} \qquad (3)
```

验证如下。记 $`A_Y`$ 为原截点的函数。$`A_T=A_Y-F`$ 除了 $`x=p`$ 的短端。由定义及 [575 第 1 节](575-height-auklet.md)，

```math
 (A_T*P)(v)=v\mathfrak S(v)(m_T(v)+1)
 -\sum_{Y< p\le T}\log p\,((F_p*P)(v)-c_p)+O(XH^{-10}),
```

这里 $`D_T-D_Y=\delta+O(H/Y)`$。另有

```math
 (A_T*A_T)(v)=v\mathfrak S(v)\left((m_T(v)+1)^2+V^2\kappa\right)+O(XH^{-10}).
```

后一式按 576 的积分计算。两枚标记都不超过 $`T`$，故第 2 节的 Poisson 估计照用，两个短段的费用仍由两端各自的对数界控制。单标记和无标记项仍逐余类积分。将 $`G=A_T-P`$ 在误差内展开平方，用 (1) 代换素端误差，即得 (3)。这里没有把 576 的截点范围直接延长到 $`T`$。

**有向目标。** 对 (3) 取中心减移位平均，除以 $`n`$ 后仍须达到 [576 第 3 节](576-height-fantail.md) 的下界。两卷积的端点权与和数无关。混合项没有 $`pq`$ 的双变量截断，可以用一份共用端点表。下一步检验能否让共线张量在所有实际和数上共用同一套端点系数，仍达到带符号比较所需的精度。

Lean 核验常数项、负指数余量、误差换向与平方展开。行估计、素数分布、积分和卷积归约均为纸面证明。
