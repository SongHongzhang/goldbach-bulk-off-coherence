# 478 · 双命中张量实现奇除数反演，余量按欧拉函数分配

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightSmew.lean)

[477](477-height-brant.md) 的损失来自较小的中心。这里让所有共同命中的素数一起决定尺度，并把同样的运算施于主弧。取偶数 $`n=2^a b`$，$`b`$ 为奇数，写

```math
 U(n)=2^a\varphi(b),\qquad
 (\mathcal D f)(n)=\sum_{d\mid b}\mu(d) f(n/d).
```

对每个偶数 $`m`$ 用它自己的试除界、移位表和主弧。以 $`R_m(v)`$ 记 [465](465-height-potoo.md) 的区间 $`I_v`$ 中的有序素数对数，置

```math
 C(m)=(\log m)^2\Delta_m R_m,\qquad
 M(m)=\Delta_m M_{\rm arc},\qquad F=C-M.
```

$`\Delta_m`$ 取中心减 $`m\pm2^j`$ 的平均，$`1\le j\le L(m)`$。

## 1. 直接用整数生成符号

对每个奇素数 $`p\le\sqrt n`$ 取两个循环移位 $`S_4,S_3`$，各作用在对应阶数的循环群上。定义

```math
 A(x)=\bigotimes_p\left(S_4^{[p\mid x]}\otimes S_3^{[p^2\mid x]}\right),\qquad
 w=\bigotimes_p\left((\delta_0-\delta_2)\otimes\delta_0\right).
```

两个因子的坐标分别模四、模三。只用同一向量和整数置换，不假设可以免费跨点缩并。定义 $`K(x,y)=w^{\mathsf T}A(x)A(y)w/(w^{\mathsf T}w)`$。局部第一因子在命中零、一、两次时分别给 $`1,0,-1`$。第二因子在任一端含 $`p^2`$ 时为零。令

```math
 d(x)=\prod_{p\mid x,\ 3\le p\le\sqrt n}p
```

只取素数，则 $`K`$ 非零要求两端有相同的 $`d`$ 且不含所测的平方，非零值恰为 $`\mu(d)`$。额外的模三轴排除了 [476](476-height-limpkin.md) 中未分开的高次幂。

## 2. 移位也要按除数放大

只取奇数 $`\sqrt n< x\le n`$，令 $`d=d(x)`$。若 $`d\nmid b`$ 或 $`d>\sqrt n`$ 则跳过。置 $`m=n/d`$，对不在同一奇数区间内的第二端将 $`K`$ 置零。计算

```math
 T(n)=\sum_x(\log m)^2
 \left(K(x,n-x)-\frac1{2L(m)}
 \sum_{j=1}^{L(m)}\sum_{\epsilon=\pm1}K(x,n+\epsilon d2^j-x)\right).
```

这里 $`m,d`$ 随 $`x`$ 变化。若一项非零，写 $`x=du,y=dv`$，两商均大于一，因平方检查而没有不超过 $`\sqrt n`$ 的素因子，故是大于 $`\sqrt n`$ 的素数。反之对固定平方自由 $`d\mid b,d\le\sqrt n`$，任何这样的素数对满足 $`u,v\le m`$ 且和为 $`m`$ 或 $`m\pm 2^j`$ 时，放大后标记恰为 $`d`$，只计一次。这里按有序端点计数。

与小表自身的限制 $`u,v>\sqrt m`$ 相比，每个和数至多损失 $`2\sqrt n`$ 行。被跳过的 $`d>\sqrt n`$ 也只有 $`m<\sqrt n`$ 行可用。因此用 $`\tau_0`$ 表示约数个数，有

```math
 \boxed{T(n)=(\mathcal D C)(n)+O(\sqrt n(\log n)^2\tau_0(n)).} \qquad (1)
```

## 3. 正系数恢复和充分条件

对每个充分大的偶数要求

```math
 \boxed{T(n)-(\mathcal D M)(n)\ge-U(n)/2304.} \qquad (2)
```

固定二进指数，在奇部上用 Möbius 反演和欧拉函数的除数和，得到

```math
 F(n)=\sum_{j\mid b}(\mathcal D F)(2^a j),\qquad
 \sum_{j\mid b}U(2^a j)=n. \qquad (3)
```

每个反演系数为一。小中心的误差按 (1) 加起来至多

```math
 O\left(\sqrt n(\log n)^2\sum_{j\mid b}
 \frac{\tau_0(n/j)}{\sqrt j}\right)=o(n),
```

末步用两次 $`\tau_0(n)\ll n^{1/8}`$，可由各素数幂上 $`k+1\le p^{k/8}`$（$`p\ge256`$）和有限多个小素数的常数得到。有限多个未要求 (2) 的小偶数贡献有界。故 $`F(n)\ge-n/2304-o(n)`$，由 [003 第 4 节](003-energy.md) 及 [465 第 3 节](465-height-potoo.md) 得题面。把 (2) 右侧再减一致的 $`o(U(n))`$ 也可以，由 (3) 先固定误差系数再去掉有限小项即可。

(2) 仍待证。这里没有把旧下界相减，所需的是变换后整张表的直接估计。下一步对 $`\mathcal D M`$ 的中心部分保留原截断，在 [001](001-multiples-of-six.md) 的非负除数展开中交换两层除数，检验是否能消掉小素因子积累。移位部分须另行分析。

Lean 核验两个循环轴的全部布尔输入、放大等式、任意实函数的除数和恢复、欧拉预算、带误差转移和有限截尾界。整个张量、素数对双射、渐近转移为纸面证明。
