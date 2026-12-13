# 011 · 用非负合数权去掉两个对数因子

2026-12-14 · [题面](../README.md) · [同权差分](010-common.md) · [有限正交性的 Lean 证明](../lean/Cube.lean)

[009](009-marks.md) 给出的带符号合数对，取绝对值后的上界比预期的素数对尺度大 $`(\log\log n)^2`$ 倍。以下构造消去这一损失。它还给出逐个偶数的**非负**合数对计数，能保留中心主弧的截尾节省。权值不再要求是整数。

## 1. 结论和仍缺的估计

以下都是纸面推导。固定充分大的偶数 $`n`$，置

```math
H=\log n,\quad h=\log H,\quad z=n^{1/h^2},
\quad D=n^{1/4-1/h^2},\quad I=(\sqrt n,n]\cap\mathbb Z.
```

只在 $`I`$ 中的平方自由合数上取权，要求每个素因子都超过 $`z`$。在这些数上令

```math
F(x)=\left(\sum_{d\mid x,\ d\le D}\mu(d)\frac{\log(D/d)}{\log D}\right)^2,
```

其余位置都取零。对任一偶数 $`|m-n|\le\sqrt n`$，设 $`C(m)=\sum_{x+y=m}F(x)F(y)`$。则一致有

```math
\boxed{H^2 C(m)=R(m)+8n\mathfrak S(m)+o(n)},\qquad
0\le H^2 C(m)\le16n\mathfrak S(m)+o(n).
```

这里 $`R`$ 是原素数对的对数加权和，$`\mathfrak S`$ 是完整奇异级数。还可在 $`C(m)`$ 中要求 $`(x,y)=1`$，结论不变。由 [001](001-multiples-of-six.md) 和 [004](004-truncation.md)，

```math
J=H^2(C(n)-AC)-9n(\mathfrak S(n)-A\mathfrak S)
      +n\mathfrak S(n)-M(n)+o(n).
```

$`M`$ 是原主弧系数，$`A`$ 是二次幂对称移位平均。系数 9 来自 $`(4-1)^2`$，见第 4 节。非负性只给出一个起点。若取固定 $`\eta>0`$，还需证明

```math
H^2(C(n)-AC)\ge 9n(\mathfrak S(n)-A\mathfrak S)
     +M(n)-n\mathfrak S(n)+(-1/1152+\eta)n
```

才足以推出原题。特别是 $`8`$ 与 $`9`$ 之间的距离仍然存在。不能把合数对的上界当作预期值。

[讨论 5351 的粗合数对](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5351#discussioncomment-20193472) 用无权计数，归一化后的基准系数随筛选深度增长。这里改用 [Selberg 筛的二次型](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/SelbergSieve_lecture_2.pdf#page=1)，配合一个带指定素因子的平方均值计算，使基准系数保持有界。

## 2. 在独立模型中，指定一个素因子后还剩多少平方质量

暂时只筛去不超过 $`Y=H^{100}`$ 的素数。记 $`W=\prod_{p\le Y}p`$，$`Z=W/\varphi(W)\asymp h`$，并令

```math
G(T)=\sum_{d\le T,\ (d,W)=1}\frac{\mu^2(d)}{\varphi(d)},\qquad G=G(D).
```

对 $`T\ge1`$ 一致有

```math
G(T)=\frac{\log T}{Z}+O(h^2).
```

为证此式，在 [008 第 3 节](008-divisors.md) 的狄利克雷卷积中把 $`p\le Y`$ 处的因子改成 $`g(p)=-1/p`$，更高次取零。$`p>Y`$ 仍取 $`g(p)=-g(p^2)=1/(p(p-1))`$，其余次幂取零。此时 $`\sum g=1/Z`$，$`\sum |g|\ll h`$，$`\sum |g(k)|\log k\ll h^2`$，最后两式用 [Mertens 估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) 即得。代入调和和即可。

对 $`Y< p\le D`$，写

```math
\psi_p(x)=\frac{1-p\mathbf1_{p\mid x}}{p-1},\qquad
T(x)=G^{-1}\!\!\sum_{\substack{d\le D\\(d,W)=1}}\!\!
  \mu^2(d)\prod_{p\mid d}\psi_p(x).
```

暂把整除事件视为独立，概率为 $`1/p`$。每个 $`\psi_p`$ 均值为零，平方均值为 $`1/(p-1)`$，不同平方自由指标对应的乘积正交。因此

```math
\mathbb E T^2=1/G.
```

这个选择还有最小平方均值的性质。在同样的乘积基底上，若系数为 $`c_d`$，要求无素数命中时取值 1，就有 $`\sum c_d/\varphi(d)=1`$。Cauchy 给出 $`\sum c_d^2/\varphi(d)\ge1/G`$。这里只在上述有限基底内优化。

指定 $`Y< p\le z`$ 整除 $`x`$，则 $`\psi_p(x)=-1`$。把 $`d`$ 与 $`pd`$ 配对，只要两项都在和中就完全消掉。再次用正交性，

```math
B_p=\mathbb E(T^2\mid p\mid x)
=\frac1{G^2}\sum_{\substack{D/p< d\le D\\(d,pW)=1}}
\frac{\mu^2(d)}{\varphi(d)}
\le \frac{\log p/Z+O(h^2)}{G^2}.
```

特别地，

```math
G\sum_{Y< p\le z}\frac{B_p}{p}
\ll\frac{\log z+h^4}{H}\ll h^{-2}.
```

后面只需对第一坐标作一次这样的估计，再交换两坐标。指定因子时的消去是把筛选下限从 $`Y`$ 提高到 $`z`$ 的关键。

## 3. 把独立计算用于固定和数

在 $`I`$ 上取 $`P(x)=\mathbf1_{x\ {\rm prime}}`$，$`V(x)=\mathbf1_{(x,W)=1}T(x)^2`$，区间外补零。写 $`S_W(m)=Z^2\prod_{p\mid W}(1-\nu_p(m)/p)`$，其中 $`p\mid m`$ 时 $`\nu_p(m)=1`$，否则为 2。注意这个 $`W`$ 比 [010](010-common.md) 的大得多。所需的三个估计为

```math
(V*V)(m)=\frac{n S_W(m)}{Z^2G^2}+o(n/H^2),
```

```math
(P*V)(m)=\left(\frac nH+O(n/H^2)\right)
       \frac{S_W(m)}{ZG}+o(n/H^2),
```

```math
\sum_{Y< p\le z}\ \sum_{\substack{x+y=m\\p\mid x}}V(x)V(y)
=\frac{n S_W(m)}{Z^2G}\sum_{Y< p\le z}\frac{B_p}{p}
+o(n/H^2).
```

星号表示整数上的加法卷积。下面说明独立模型的误差，尤其是第三式中附加素数的代价。

### 3.1 两类除数的展开

对大于 $`Y`$ 的素数，直接展开 $`T(x)=\sum_{a\mid x}\lambda_a`$，其中 $`a\le D`$ 平方自由且与 $`W`$ 互素，

```math
\lambda_a=\frac{\mu(a)a}{\varphi(a)G}
 \sum_{b\le D/a,\ (b,aW)=1}\frac{\mu^2(b)}{\varphi(b)}.
```

所以 $`|\lambda_a|\le a/\varphi(a)\le2`$，因为 $`a`$ 至多有 $`H`$ 个大于 $`Y`$ 的素因子。平方后按最小公倍数合并，得到 $`T(x)^2=\sum_{l\mid x}c_l`$，其中 $`l\le D^2`$ 平方自由，$`|c_l|\le4\cdot3^{\omega(l)}`$。每个素数可选左、右、两边。

小素数不能逐个模 $`W`$ 的类来数。对两端都要互素的情形，把每个 $`p\le Y`$ 的坏事件定义为 $`x\bmod p\in\{0,m\}`$。只对这些坏事件作容斥，取相邻的奇、偶两阶 $`\lceil h\rceil`$ 和 $`\lceil h\rceil+1`$ 夹逼。因为乘在外面的是非负的 $`T(x)^2T(y)^2`$，带额外整除条件时也适用。单端有素数的情形只筛另一端。两种计算中，小素数独立模型的总坏概率和均为 $`O(\log h)`$，所以夹逼宽度对每个固定 $`A>0`$ 都是

```math
O\left(\frac{(C_0\log h)^{\lceil h\rceil}}{\lceil h\rceil!}\right)
=O_A(H^{-A}).
```

两端整数时局部坏概率为 $`\nu_p(m)/p`$，单端素数时为 $`\mathbf1_{p\nmid m}/(p-1)`$，两种存活率恰为 $`S_W(m)/Z^2`$ 和 $`S_W(m)/Z`$。

### 3.2 两端都是筛权

对上述容斥的每个指标，使用中国剩余定理。小素数的全部选法连同剩余类数至多 $`\exp(O(h^2))`$。每端 $`\sum_l|c_l|\ll D^2 H^3`$，可将 $`3^{\omega(l)}`$ 用三重除数函数控制。第三式即使再逐个枚举 $`p\le z`$，取整总误差也至多

```math
\exp(O(h^2)) zD^4 H^6=o(n/H^2).
```

这里 $`zD^4=n^{1-3/h^2}`$。区间长度为 $`n+O(\sqrt n)`$，以下绝对密度和只有对数幂大小，故可用 $`n`$ 代替。

在 $`q>Y`$ 处，实际的两个整除事件 $`q\mid x`$、$`q\mid y`$ 各有概率 $`1/q`$。同时发生的概率是 $`\mathbf1_{q\mid m}/q`$，独立模型则是 $`1/q^2`$。若未强制指定 $`q`$，只有两侧的除数都含 $`q`$ 时才有差别。将各素数处的密度逐一替换，指定一处差别后，对其他处放开除数大小限制并取绝对值，总因子至多为常数倍的

```math
\prod_{Y< q\le D^2}\left(1+\frac6q+\frac9{q^2}+
\frac{9\mathbf1_{q\mid m}}q\right)\ll H^6.
```

这里用到

```math
\sum_{q>Y}\left(\frac1{q^2}+\frac{\mathbf1_{q\mid m}}q\right)
\ll H/Y .
```

若已指定 $`p\mid x`$，则在 $`p`$ 处不论第一个除数是否含 $`p`$，都计作需要 $`p\mid x`$。该处绝对密度和为 $`O(1/p)`$，实际与独立之间的差至多 $`O(1/p^2+\mathbf1_{p\mid m}/p)`$。因此差别出在别的 $`q`$ 时，汇总标记只多花 $`\sum_{p\le z}1/p\ll h`$。差别就在 $`p`$ 时直接用上式。总密度误差 $`O(h H^7/Y)`$ 足够小。由独立模型的两次平方均值计算得到第一、第三式。

### 3.3 一端是素数

展开另一端后，模数为 $`sl`$，其中 $`s\mid W`$ 只含至多 $`\lceil h\rceil+1`$ 个素因子。它满足

```math
sl\le D^2\exp(O(h^2))\le n^{1/2-1/h^2}.
```

分解唯一。若 $`(sl,m)>1`$，所需的素数大于 $`\sqrt n`$，没有贡献。其余情形用 [Bombieri–Vinogradov 定理 9.2.1](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12)，在两个端点相减。设 $`E_q`$ 表示定理中对端点和既约类取最大值的误差。平方自由模数上的系数绝对值至多 $`4\cdot3^{\omega(q)}`$。由 Cauchy 和平凡界 $`E_q\ll nh/q`$，

```math
\left(\sum_q3^{\omega(q)}E_q\right)^2
\le\left(\sum_q E_q\right)
  \left(\sum_q9^{\omega(q)}E_q\right)
\ll_A(n/H^A)nhH^9.
```

取足够大的固定 $`A`$ 即可。主项的大素数部分把 $`1/q`$ 改为 $`\mathbf1_{q\nmid m}/(q-1)`$。按 3.2 的逐处替换，差别总和 $`O(H^4/Y)`$。独立模型给出 $`1/G`$，再乘小素数存活率和区间对数积分即得第二式。

## 4. 去掉素数和小素因子

由 $`Y=H^{100}`$ 和第 3 节的大素数尾界，$`S_W(m)=\mathfrak S(m)(1+O(H/Y))`$。又

```math
\frac H{ZG}=4+O(1/h^2),\qquad \mathfrak S(m)\ll h.
```

因此乘回 $`H^2`$，第 3 节三个主项分别是

```math
16n\mathfrak S(m)+o(n),\qquad 4n\mathfrak S(m)+o(n),\qquad o(n).
```

$`I`$ 中的素数上 $`T(x)=1`$，故 $`U=V-P`$ 非负且在素数上为零。展开 $`U*U`$，再用 [003](003-energy.md) 的换权估计，删去一端不超过 $`\sqrt n`$ 的代价至多 $`2\sqrt n H^2`$，得到

```math
H^2(U*U)(m)=R(m)+(16-2\cdot4)n\mathfrak S(m)+o(n).
```

非负性给出 $`U*U\le V*V`$，也允许直接用第三式删掉任一端含 $`p\le z`$ 的配对。在剩下的数上，合数权为 $`T(x)^2`$。还需把它换成开头不含 $`G`$ 的简式。

## 5. 换成显式的截断除数和

若所有素因子都大于 $`z`$，则 $`\Omega(x)\le h^2`$，计重数。于是 $`|T(x)|\le2^{1+h^2}=n^{o(1)}`$，开头的截断除数和也有此界。至少一端非平方自由的有序对数目至多 $`2n\sum_{j>z}j^{-2}`$，两端有公共素因子的有序对数目至多 $`n\sum_{p\mid m,\ p>z}1/p`$。乘上这些次幂权后仍为 $`o(n/H^2)`$，因为 $`\log z=H/h^2`$ 远大于 $`h^2`$。

对 $`a\le D`$ 且 $`a\mid x`$，第 3 节的 $`\lambda_a`$ 满足

```math
\lambda_a=\mu(a)\left(\frac{\log(D/a)}{\log D}+O(h^3/H)\right).
```

在求和中去掉 $`(b,a)=1`$ 的限制，损失至多 $`G\sum_{p\mid a}1/(p-1)\ll Gh^2/z`$，并且 $`a/\varphi(a)=1+O(h^2/z)`$。再用第 2 节的 $`G(D/a)`$ 公式即可。

为了控制误差累积，以下对两个权都适用。若 $`x`$ 平方自由、所有素因子大于 $`z`$ 且有 $`j`$ 个素因子，则这类 $`x\le n`$ 的个数至多

```math
\frac n{j!}\left(\sum_{z< p\le n}\frac1p\right)^j
\le \frac{n(3\log h)^j}{j!}.
```

这是因为每个乘积 $`x`$ 的计数可用 $`n/x`$ 控制。两种权的平方都至多 $`16\cdot16^j`$。因此在 $`j>K=\lceil100 h/\log h\rceil`$ 处，两种权各自的平方和均为 $`O(nH^{-80})`$，全部平方和为 $`O(n h^{48})`$。用 Cauchy，可删去任一端超过 $`K`$ 个素因子的配对，代价 $`o(n/H^2)`$。

在剩下的数上，$`2^K=H^{o(1)}`$，所以每对的权重误差至多 $`H^{-1+o(1)}`$。还需控制有序对数目。用 [003 第 2 节](003-energy.md) 的大筛计数，将筛选上限改为 $`z`$。仍有至少一半除数权落在 $`d\le\sqrt n`$，两端都没有小素因子的配对至多

```math
\ll \frac{n\mathfrak S(m)}{\log^2 z}
\ll \frac{n h^5}{H^2}.
```

所以换权总误差为 $`o(n/H^2)`$。这就证明了第 1 节的两个公式。

## 6. 对实际配对的进一步限制

若 $`x=pq`$，$`p< q`$，则 $`q>n^{1/4}>D`$，故 $`F(x)=\min(1,\log p/\log D)^2`$，这里假定两素因子都大于 $`z`$ 且 $`x\in I`$。若 $`x`$ 至少有三个不同素因子，且最大素因子 $`q`$ 满足 $`x/q\le D`$、$`q>D`$，则所有参与的除数恰为 $`x/q`$ 的除数，常数项和对数项均被 Möbius 求和消掉，$`F(x)=0`$。特别是 $`q>n/D`$ 时，只有半素数可能留下。

下一项检验是按素因子个数和最小素因子分层。第 5 节的粗略尾界要到 $`100h/\log h`$ 才能用。若能证明指数加权的双侧尾界，就可以在移位平均中只保留固定多层，并量化中心需要多算的层数。

## 核验范围

[Cube.lean](../lean/Cube.lean) 中的 $`\psi_p`$ 用两个布尔取值表示。以下定理仅覆盖独立模型。

| Lean 定理 | 内容 |
| --- | --- |
| BOC.Cube.local_pair | 一个素数的均值及平方均值 |
| BOC.Cube.pair | 乘积基底的正交性 |
| BOC.Cube.diagonal | 任意系数的平方均值公式 |
| BOC.Cube.shell | 强制命中一个素数后，两个截点之差只留下边界区间 |

Lean 4.36.0，Mathlib 版本同 009，仅标准三公理。可在相同版本下运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Cube.lean
```

对真实整数的容斥、分布定理、误差和渐近归约没有完成 Lean 形式化。原题未证。
