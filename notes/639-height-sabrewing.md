# 639 · 把参照放回每一个真标记行，原初段的绝对误差和降到小量

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightSabrewing.lean)

沿用 [575](575-height-auklet.md) 的 $`B,P,R,V`$，取 [632](632-height-piha.md) 的长素数指示 $`U`$。固定右端

```math
 r=\frac1{HV},\qquad f(y)=U(y)-rR(y),\qquad
 g(y)=f(y)+r=U(y)+r(1-R(y)).
```

在整个循环群上 $`0\le g\le1`$，其中 $`U,R`$ 在有效区间外补零。令 $`S_v=v\mathfrak S(v)`$，$`F_p(x)=R(x)[p\mid x][x>p]`$ 限于有效区间。对每个 $`p>Y`$ 定义

```math
 D_p(v)=H(F_p*f)(v),\qquad
 d_p(n)=\mathbb A_s D_p(n+s)-D_p(n).
```

卷积可按正整数计算，$`d_p`$ 改用循环群上的 $`g`$ 不变。所有行使用完全相同的右端。

**纸面定理。** 有

```math
 \boxed{\begin{aligned}
 \sum_{p>Y}(\log p)D_p(v)&=S_v-(P*P)(v)+o(X),\\ \frac{J(n)}n&=\mathfrak S(n)-a_0(n)+\frac1n\sum_{p>Y}(\log p)d_p(n)+o(1).
 \end{aligned}} \qquad (1)
```

并且对 632 的整个初段 $`\mathcal I`$，一致有

```math
 \boxed{\sum_{p\in\mathcal I}(\log p)|D_p(v)|=o(X).} \qquad (2)
```

这使 [638](638-height-shrikelet.md) 中的初段障碍消失，尚不能断定外段的绝对值和也小。

## 1. 一个只出现一次的对数积分

令 $`m(v)=V(\log v-1-D_Y)-1`$。首先求

```math
 (B*R)(v)=S_v V m(v)+O(XH^{-10}). \qquad (3)
```

按 575 第 1 节用 $`A_Y-P`$ 代替 $`B`$。在 $`A_Y*R`$ 中按 [576 第 1 节](576-height-fantail.md) 对 $`x,v-x`$ 做两根容斥。无标记项的对数积分是 $`v(\log v-1)`$，密度 $`V^2\mathfrak S(v)`$ 至相对 $`O(H/z)`$。带单个 $`z< p\le Y`$ 标记的密度再乘 $`1/p`$，包括 $`p\mid v`$ 的情况。取整和分部求和费用 $`X^{1/2+o(1)}`$，容斥尾部取 $`H^{-40}`$。用 $`1/(p-1)`$ 代替 $`1/p`$ 的和差 $`O(H/z)`$。得到

```math
 (A_Y*R)(v)=S_vV^2(\log v-1-D_Y)+O(XH^{-15}).
```

再减 575 第 3 节的 $`(P*R)(v)=S_vV+O(XH^{-20})`$ 即证 (3)。本式只有左边有对数，故没有双对数积分常数。现在

```math
 H(B*f)(v)=H(B*U)(v)-(B*R)(v)/V.
```

先前的 $`S_vm(v)`$ 恰好抵消。由 575 式 (2)、第 3 节及 576 第 3 节得 (1)。

## 2. 绝对值必须在同行相减后取

记 $`c_p=S_v V/p`$。对 $`Y< p\le T=X^{0.513}`$，两根容斥加一枚标记给

```math
 \sum_{Y< p\le T}\log p\left|(F_p*R)(v)/V-c_p\right|\ll XH^{-10}.
```

每行上、下层分别夹计，故可取绝对值，删 $`x=p`$ 和取整总费用仍至多 $`X^{0.513+o(1)}`$。对 $`p\in\mathcal I`$，[638 第 1 节](638-height-shrikelet.md) 的素数余类分布也给

```math
 \sum_{p\in\mathcal I}\log p\left|(F_p*P)(v)-c_p\right|\ll XH^{-10}.
```

此处使用逐模最大误差的总和，大标记由模数唯一确定，故同样允许逐行绝对值。将 $`P`$ 换成 $`HU`$ 时逐点先取绝对值，按 575 第 3 节以 $`B`$ 作非负上界，总费用 $`O(Xh^2V)+o(X)=o(X)`$。这证明 (2)，也推出相同的 $`d_p`$ 估计。

超过初段但仍在 $`T`$ 内，[587 式 (1)](587-height-turaco.md) 给出更准确的未决量

```math
 \sum_{Y< p\le T}(\log p)\left|D_p(v)+(F_p*G_*)(v)-c_p B_Z(v/T)\right|=o(X).
```

右边的合数端误差能否独自控制仍待证。

**下一步。** 把 $`g`$ 同时舍入成单份零一表，核全部中心的逐素绝对误差。再对 637 的两层费用分别去掉舍入，确定剩余的无向充分条件。

Lean 核扣除、单行密度、常数平移、范围和绝对值传递。筛、素数分布与解析归约为纸面证明。
