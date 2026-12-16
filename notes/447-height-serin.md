# 447 · 一个卷积系数和两个整数的最大公因数

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightSerin.lean)

[412](412-height-lily.md) 在大素数带上用两阶外幂，移位重数超过截点时要估计损失。下面用题面**全体高素数**，在两点的一行两列上保留全部重数。先给出只用固定模数的截断版本，再把模数换成由移位决定的整数。

## 1. 系数中的位置标记

沿用 [001](001-multiples-of-six.md) 的 $`P_n,L`$ 及实际主弧。写 $`S=P_n,H=\log n,h=1+\log H,V=\{\pm2^j:1\le j\le L\},N=2L`$。置

```math
 B=\prod_{p\in S}p,\quad F(X)=\sum_{p\in S}X^p,\quad
 G(X)=\sum_{p\in S}(B/p)X^p,\quad b=G(1),\quad a_v=[X^v]FG.
```

若 $`T_v=\{p\in S:v-p\in S\}`$，则 $`a_v=\sum_{p\in T_v}B/p`$。$`p\in S`$ 处除 $`B/p`$ 外各项都为零模 $`p`$，而 $`B/p`$ 为单位。包括 $`v=2p`$ 时，该项也只出现一次。还有 $`XG'=BF`$，所以 $`2B a_v=v[X^v]G^2`$。写 $`D_v=\prod_{p\in T_v}p`$，则

```math
 \gcd(B,a_v)=B/D_v,\qquad \gcd(B,b-a_v)=D_v. \qquad (1)
```

[Lean](../lean/HeightSerin.lean) 的 $`\mathrm{exactPower}`$ 对任意有限素数集及其任意子集证明了第一式的带幂、带公因子版本。第二式用补集。

## 2. 固定模数与截断

置 $`c_p={\bf1}_{p\in T_n},\ k_p=\sum_{\delta\in V}{\bf1}_{p\in T_{n+\delta}}`$。用 $`g(x)=x^2+B`$。在 $`p\mid B`$ 处，若 $`p\nmid x`$ 则 $`g(x)`$ 为单位。否则 $`p^2\mid x^2`$ 而 $`p^2\nmid B`$，所以指数恰为一。令

```math
 Y=g(a_n)^N\prod_{\delta\in V}g(b-a_{n+\delta}),\qquad
 d_R=\gcd(B^{N+R},Y),\quad R\ge1\ \text{为整数}.
```

则 $`v_p(Y)=N(1-c_p)+k_p`$ 对 $`p\mid B`$ 成立。相较于 [438](438-height-redstart.md) 的多项式系数乘法，这个平方加常数的构造在指定素数处可用单个数完成。模数以外的素因子由最大公因数去掉。截断误差为

```math
 0\le\log d_N-\log d_R=\sum_{p:c_p=0}(k_p-R)_+\log p
 \le\frac1{4R}\sum_{p\in S} k_p^2\log p\ll n/R.
```

最后一步直接对 [106 第 3 节](106-critical-band.md) 的全体高素数展开平方。对角和为 $`O(Nn/H^2)`$，异移位为 $`O(N^2 n/H^3)`$，用该篇式 (4) 和 Hölder 平均根碰撞因子。再乘 $`H`$ 即可。这里没有 [410](410-height-flute.md) 限制到大端时的边界差异。

## 3. 模数只用移位决定

取 $`U=\prod_{\delta\in V}\gcd(B,b-a_{n+\delta})`$，由 (1) 和 Cauchy，$`\log U=\sum k_p\log p\ll n`$。于是 $`UB^N`$ 在 $`p\mid B`$ 处的指数恰为 $`N+k_p`$。可把 $`Y`$ 对这个模数取余附上模数，也可直接用更短的公式

```math
 \boxed{d=d_N=\gcd(UB^N,Ua_n^N)=U(B/D_n)^N.} \qquad (2)
```

将第二坐标用 $`U(a_n\bmod B)^N`$ 替换，公因数不变。由 [12 月 14 日稿的两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，尺度一、距离一时两坐标行的总局部损失为 $`\log d`$。实欧氏范数对数为 $`N\log B+\log U+O(1)`$，相较固定模数的 $`(N+R)\log B+O(1)`$，不需要为趋零截断误差取趋于无穷的 $`R`$。

## 4. 所需的上界

按 [003](003-energy.md) 第 1、2 节，任一所用和数 $`v`$ 处，全圆有序和换成 $`H\log D_v`$ 的代价至多

```math
 H\sqrt{|T_v|\sum_{q\in S}(H-\log q)^2}\ll n\sqrt{h/H}.
```

由 001，记 $`\Delta M`$ 为中心主弧减移位主弧平均，则

```math
 J(n)=\frac H N(N\log B-\log d)-\Delta M+O(n\sqrt{h/H}).
```

因此对所有充分大偶数，待证的充分条件为

```math
 \boxed{\log d\le N\log B-A,\qquad
 A=\frac N H(\Delta M-n/2304).} \qquad (3)
```

[316](316-height-row.md) 只看小端并把另一端作为极点，这里由卷积保留两个方向，无须乘二。比较定理应用到 (2) 给出的上界仍比 (3) 多出 $`\log U+A+O(1)`$。在 $`6\mid n`$ 时 001 给出正的线性量级缺口。下一步检查能否取较小的非零整组合，尤其要区分很小的余数和精确的零。

Lean 核验平方提升、任意子集标记、公因数幂次、截断的标量界及系数对称代数。筛、卷积微分、两点比较与渐近归约为纸面推导。
