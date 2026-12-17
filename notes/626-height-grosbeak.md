# 626 · 全部反射共用一个尺度，参照由原矩阵的一段行号扣除

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightGrosbeak.lean)

从 [625](625-height-yellowhammer.md) 的矩阵出发。保留左因子和所有真实余因子权，只改上轮为零的右系数。以下 $`X`$ 是二次幂，$`d=8X`$。固定

```math
 \tau=\frac4{3\sigma}\log H,\qquad \lambda=\tau X/H,\qquad
 \sigma=0.0015 .
```

**纸面定理。** 有一对预先确定的可逆对角矩阵，元素均为代数整数。所有和数 $`v`$ 只改变中间的反射置换。矩阵的几何值、行列式绝对值与各自两端数据均不随 $`v`$ 变。取距离一和上述同一尺度，写 $`E_p(v)`$ 为局部值指数。令

```math
 \mathcal L(v)=H\sum_{Y< p\le3X}(\log p)E_p(v).
```

则对所有实际偶数和有同一个常数 $`C_X`$ 使

```math
 \boxed{\mathcal L(v)=C_X+(P*P)(v)-v\mathfrak S(v)+o(X).} \qquad (1)
```

特别地，冻结积分满足

```math
 \boxed{\frac{J(n)}n=\mathfrak S(n)-a_0(n)
 +\frac{\mathcal D_n\mathcal L}{n}+o(1).} \qquad (2)
```

这里 $`\mathcal D_n`$ 是中心减正负幂移位平均。读数是局部值**指数**的正权和，不能直接替换成局部值之和。

## 1. 固定尺度必须保留有限积分

用 [575](575-height-auklet.md) 的 $`B,D_Y=\sum_{z< p\le Y}(\log p)/(p-1)`$ 与 $`V`$。置

```math
 m(v)=V(\log v-1-D_Y)-1,\qquad
 k_X=HV\int_{1/2}^{0.513}\int_\sigma^{0.0017}
 \frac{e^{-\tau ab}}{b(1-b)}\,db\,da .
```

由 625，$`k_X\to9e^{-\gamma}/(8(1-\sigma))`$。本轮需要更精确的

```math
 Q_v(\tau)=(B*P)(v)+v\mathfrak S(v)k_X+o(X). \qquad (3)
```

核对 625 证明在取极限之前的误差。矩形外相对误差 $`O(\tau^2 e^{-0.0000195\tau})`$，取整相对误差 $`O(\tau/L)`$，调整左端的相对误差 $`O(\tau U/H)`$，三者乘 $`h`$ 后都趋零。矩形内换成密度和素数定理分部求和可取任意固定对数节省。固定 $`r`$ 去权时删 $`rq< v/H^{10}`$ 的费用相对于 $`vV\mathfrak S(v)/(rH)`$ 至多 $`O(H^{-9}/V)`$，余段相对误差 $`O(h/H)`$。故乘上 $`\mathfrak S(v)\ll h`$ 仍可略。最后 575 第 3 节换回 $`P`$ 的归一误差本身是 $`o(1)`$。这证明 (3)，不能仅把 625 的极限常数乘回无界的奇异级数。

## 2. 在中段截出一小段行号

按升序取 $`Y< p\le T`$ 的一个初段 $`\mathcal J`$，使其倒数对数和 $`\delta'`$ 首次达到

```math
 \frac{m(X)+k_X}{HV^2}\sim \frac1{2V}.
```

由 Mertens 公式，$`D_Y\sim H/2`$，而整段质量为 $`(0.013+o(1))H`$，故可取。越出量至多 $`H_0/Y`$。令 $`F'=\sum_{p\in\mathcal J}(\log p) I_p`$。取 $`R`$ 为 $`[1,3X]`$ 上的 $`z`$ 粗数指示，外面补零。则

```math
 H(F'*R)(v)=v\mathfrak S(v)HV^2\delta'+o(X)
 =v\mathfrak S(v)(m(v)+k_X)+o(X). \qquad (4)
```

的确，[576 第 1 节](576-height-fantail.md) 的两根容斥另加标记 $`p\mid x`$，局部密度为 $`V^2\mathfrak S(v)/p`$ 至相对 $`O(H/z)`$。标记与小筛互素，即使 $`p\mid v`$ 也不变。扣掉 $`x=p`$ 及取整总费用 $`X^{0.513+o(1)}`$。最后一步用 $`m(v)-m(X)=V\log(v/X)`$ 及 $`hV=o(1)`$。

## 3. 不扩充矩阵

令 $`\Omega'`$ 为 $`\Omega`$ 中删掉 $`\mathcal J`$ 的素数后的乘积。保留 625 中 $`y\in\mathcal Y`$ 的所有 $`D(y)`$，其余改为

```math
 D'(y)=
 \begin{cases}
 \Omega^{1/X},&R(y)=1,\ y\notin\mathcal Y,\\ (\Omega')^{1/X},&R(y)=0 .
 \end{cases}
```

这里 $`\mathcal Y`$ 是 $`R=1`$ 的子集。新右因子在所有嵌入下的对数模仍一致有界，扩域次数至多 $`MX`$。矩阵为 $`A(x)[x+y=v]D'(y)`$，其中第一种未改的情形记作 $`D'=D`$。行列式的模是左右系数模各自的乘积。由 [623](623-height-greenfinch.md) 的距离一直和计算，所有上覆处相同，且

```math
 |D'(y)|_p^\lambda
 =|D(y)|_p^\lambda+[p\in\mathcal J]\,(1-R(y))
 +O(e^{-\tau a_p}).
```

因为 $`a_p=\log_X p>0.49`$，误差小于 $`H^{-400}`$。只在乘上 $`I_p(x)`$ 后才略去这个误差。实际用的是

```math
 E_p(v)=\sum_y|D'(y)|_p^\lambda
 -(1-p^{-\lambda})\sum_x I_p(x)|D'(v-x)|_p^\lambda.
```

首项保持原样，与反射无关。第二项可以把前因子换为一，因 $`p^{-\lambda}`$ 指数小，且 $`\sum_p(\log p)N_p\ll XH`$。以同一界累计上面的 $`H^{-400}`$。得到

```math
 \mathcal L(v)=C_X-Q_v(\tau)+H(F'*R)(v)+o(X),\qquad
 C_X=H\sum_p(\log p)
 \left(\sum_y|D'(y)|_p^\lambda-[p\in\mathcal J]N_p\right).
```

将 (3)、(4) 代入，参照中的 $`k_X`$ 抵消。由 575 式 (2) 得 (1)，再按 [576 第 3 节](576-height-fantail.md) 得 (2)。本次由单端等式直接扣除参照，若换回 [587](587-height-turaco.md) 的双端等式，原来的 $`V^2\kappa,D_T,B_Z`$ 仍须照计。

**尚缺的估计。** 足以证明 $`\mathcal D_n\mathcal L/n\ge-(\mathfrak S(n)-a_0(n)+1/2304)`$。当前等式没有独立给出它。下一步检验能否先把移位全部放到一个固定端点，使局部值的正权和直接保留方向，同时消除对巨大常数 $`C_X`$ 的相减。

Lean 核读数差、参照消项、外部指数余量与预算传递。筛、泛函及整体归约为纸面证明。
