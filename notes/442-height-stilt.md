# 442 · 从同一份符号独立生成两端

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightStilt.lean)

[441](441-height-veery.md) 有交换对称性。现在可以更进一步，使两侧在给定一个有限随机变量后条件独立同分布。因此任意相同函数作用在两侧，乘积的期望都非负。下面证明这种额外限制不妨碍扣除主弧。

## 1. 给定符号后重抽振幅

保留 [440](440-height-pipit.md) 的区间和主弧矩阵 $`P`$，取

```math
 B=\sqrt{1-P},\qquad Q=1-B,\quad
 R=1-\tfrac\pi2 Q,\quad S=\sqrt{1-R^2}.
```

由 $`0\le 1-\sqrt{1-x}\le x`$ 对 $`0\le x\le1`$ 成立，$`0\le Q\le P`$，适用 441 的全部矩阵界。

先抽独立均匀符号 $`x_i`$。给定 $`x`$，独立运行两次以下步骤，得到 $`y_1,y_2`$。

* 独立取两份标准正态向量 $`d,b`$，令 $`g_i=x_i|d_i|`$。
* 输出 $`y=\mathrm{sgn}(Rg+Sb)`$，逐坐标取符号。

每次的 $`g`$ 在无条件下为标准正态向量。故每份输出在符号立方体上均匀。记 $`Tf(x)=\mathbb E(f(y)\mid x)`$。由 441 的交换对称性，$`T`$ 在均匀内积下自伴。任意两个实函数满足

```math
 \mathbb E f(y_1)k(y_2)=\langle Tf,Tk\rangle
 =\langle f,T^2k\rangle. \qquad (1)
```

特别取 $`k=f`$ 得到非负平方。这里共用的是符号，连同一个坐标的振幅也在两次中独立抽取。

## 2. 线性形式与同向概率

对单位向量 $`v`$，以 441 的 $`\alpha=\sqrt{2/\pi}`$ 记

```math
 Z_v=\langle v,x\rangle-\alpha\tfrac\pi2\langle Qv,g\rangle+
              \alpha\langle Sv,b\rangle .
```

这恰是 441 第 3 节的线性近似。由该篇式 (1) 及 $`u=|\mathfrak M_n|`$，

```math
 \mathbb E(\langle v,y\rangle-Z_v)^2\ll\sqrt u+nu^3,\qquad
 \mathbb E Z_v^2=1,\qquad
 \mathbb E(Z_v\mid x)=\langle Bv,x\rangle . \qquad (2)
```

最后一步用 $`\mathbb E(g_i\mid x)=\alpha x_i`$。故 $`T`$ 在一次函数上的输出与 $`x\mapsto\langle Bv,x\rangle`$ 的均方差也至多是同一上界。给两个单位向量 $`A,C`$，分别使用第一、第二次运行中的变量，得到

```math
 \mathbb E Z_A^{(1)}Z_C^{(2)}
 =\langle BA,BC\rangle=\langle A,(1-P)C\rangle. \qquad (3)
```

若误用同一份 $`g`$，右边的矩阵将是 $`(1-\alpha^2)1+\alpha^2 R^2`$，二次项不再匹配。

假定 $`\|A\|_\infty+\|C\|_\infty\ll H^2/\sqrt n`$。对 (3) 中的两个变量联合做 [440 第 3 节](440-height-pipit.md) 的平滑替换。坐标之间独立，单个坐标中有一个符号和两套独立的振幅与噪声，三阶绝对矩仍一致有界。按 441 第 1 节，各系数至多为 $`O(H^2/\sqrt n)`$，系数平方和有界。替换后的正态边际均为标准正态，相关为 (3)，即使相关等于正负一，边界条带仍由边际控制。取宽度 $`H^{-3}`$，分别以 (2) 控制两个变量的误差，得

```math
 \boxed{\mathbb P\{\langle A,y_1\rangle\langle C,y_2\rangle>0\}
 =\frac12+\frac{\arcsin\langle A,(1-P)C\rangle}{\pi}+O(H^{-3}).} \qquad (4)
```

两侧任一平局的概率也为 $`O(H^{-3})`$。

## 3. 还差的方向

取 441 的 $`A,C`$，记 (4) 左端为 $`p`$。仍有 $`\pi H(p-1/2)=J(n)/n+O(1/H+h^3/H^2)`$。令 $`f(x)=\mathrm{sgn}\langle A,x\rangle`$，$`k(x)=\mathrm{sgn}\langle C,x\rangle`$，平局取零，则

```math
 2p-1=\left\|T\frac{f+k}2\right\|^2-
        \left\|T\frac{f-k}2\right\|^2+O(H^{-3}).
```

(1) 给出两个非负项，但没有比较它们的大小。一般取 $`k=-f`$ 会使内积非正，故需要使用题面的反射和移位结构。要证的仍是 $`p\ge1/2-1/(2304\pi H)`$ 这一充分条件。下一步将每一对正负移位都分成两个半步差，争取让两侧使用同一个函数，再单独计算反射产生的符号。

Lean 核验平方根的标量关系、有限矩阵的转置合并、条件独立的有限求和、正半定性和极化恒等式。连续随机变量、抽样误差及整体归约是纸面推导。
