# 031 · 从正实参数上的奇偶相关回到素数对

2026-12-14 · [题面](../README.md) · [前一篇](030-exponential.md) · [Lean](../lean/ParityTransfer.lean)

[030](030-exponential.md) 的大参数估计允许素数对质量为零。这次在**两端同时乘上刘维尔符号**，把尚未控制的除数位置反射到原点附近。反射后只需在有限个正实参数上作检验，就能给出原点导数的界。以下是纸面归约，所需的双侧符号估计尚未证明。

## 1. 一组只看加权整数的检验

设 $`n`$ 是充分大的偶数，$`H=\log n`$，$`h=\log H`$，$`\ell=\log h`$。对 $`m`$ 等于 $`n`$ 或者题面中某个 $`n\pm 2^j`$，写 $`H_m=\log m`$。定义

```math
A_{s,m}(x)=\prod_{p\mid x,\ p\ {\rm prime}}(1-p^{-s/H_m}),\qquad
C_m(s)=\frac{H_m^2}m\sum_{x=1}^{m-1}
 \lambda(x)\lambda(m-x) A_{s,m}(x) A_{s,m}(m-x),
```

其中 $`\lambda(x)=(-1)^{\Omega(x)}`$，素因子按重数计算。此和不要求互素，也不要求平方自由。实 $`s>0`$ 时每个乘积权介于 0 与 1 之间。写 $`R(m)=\sum_{p+q=m}\log p\log q`$，计全部有序素数对，记

```math
D_m=R(m)/m-\mathfrak S(m).
```

为同时处理单个和数和原题的移位差，对任意一列 $`Y_m`$ 定义

```math
\mathcal B_nY=Y_n-\frac1{2L_n}
 \sum_{j=1}^{L_n}\sum_{\sigma=\pm1}
 \frac{n+\sigma 2^j}{n}\,Y_{n+\sigma 2^j}.
```

以下也允许把 $`\mathcal B_n Y`$ 改成 $`Y_n`$。定义

```math
r=1024\ell,\qquad U=256r,\qquad N=\lceil 4U\rceil,\qquad
s_j=\frac{U+\ell}2+\frac{U-\ell}2\cos\frac{(2j-1)\pi}{2N}
\quad(1\le j\le N).
```

这些是区间 $`[\ell,U]`$ 内的切比雪夫节点。**对每个充分大的偶数，以下蕴含成立。**

```math
\boxed{
\max_{1\le j\le N} e^{s_j}|\mathcal B_n C(s_j)|\le h^4
\quad\Longrightarrow\quad
|\mathcal B_n D|\ll h^{-1/5}.}
\qquad (1)
```

系数较大，但检验个数仅为 $`O(\log\log\log n)`$。第二节会说明 $`\lambda`$ 也可以换成莫比乌斯函数。若采用移位差，则由 [004](004-truncation.md)、[007](007-clip.md) 与 [023 式 (3)](023-hyperbola.md) 中相同的端点处理，冻结积分的实部满足

```math
J(n)/n=\mathfrak S(n)-M(n)/n+\mathcal B_n D+o(1),
\qquad M(n)/n\le \mathfrak S(n)+o(1).
\qquad (2)
```

这里 $`M(n)`$ 为中心主弧项。于是每一个充分大的失败偶数，都必定有某个 $`s_j`$ 使 (1) 左边的上界失效。如果只采用中心项，(1) 直接检验完整的素数对渐近式。并没有证明任一版本的左侧不等式对所有充分大的偶数成立。

## 2. 反射和截断

用 [030 第 3 节](030-exponential.md) 的 $`T_m`$，但在本篇把归一化改成 $`H_m^2/m`$，即记 $`\mathcal T_m=\mathfrak S(m)T_m`$。它作用于 $`u=(\log a)/H_m,v=(\log b)/H_m`$ 上的函数，$`a\mid x,b\mid y`$，$`x+y=m`$，$`x,y>1`$ 且互素，除数符号为 $`\mu(a)\mu(b)`$。令

```math
w=2-u-v,\qquad \kappa=39/40 .
```

在 030 的剩余集合 $`\mathcal K`$ 上，$`0\le w\le37/38 <\kappa`$。选固定光滑函数 $`\chi(w)`$，在 $`[0,37/38]`$ 的邻域取 1，$`w\ge\kappa`$ 时为零。定义整函数

```math
F_m(z)=\mathcal T_m\big(\chi(w)e^{-zw}\big).
```

我们需要三个性质，常数对所用的 $`m`$ 一致。

```math
\begin{aligned}
|F_m(z)|&\ll h(1+|z|)^8\exp(\kappa\max(0,-\Re z)),\\[3pt]
|F_m(0)|+|F_m'(0)|+
\left|F_m''(0)/2-D_m\right|&\ll_A H^{-A},\\[3pt]
F_m(s)&=C_m(s)+O\left(h(1+s)^8e^{-3s/2}+H^{-1/3}\right)
\quad(0\le s\le U).
\end{aligned}
\qquad (3)
```

第二行中 $`A`$ 可任取固定正数。

**第一行。** 对测试函数作傅里叶反演，用 030 式 (4) 在虚轴的界。两个坐标各分部积分四次即可。把测试函数延到单位方块外时，乘一个固定紧支撑截断，另在 $`w<0`$ 用宽度 $`1/(1+|z|)`$ 的光滑截断，保持 $`w\ge0`$ 上的值。这样指数至多多出常数因子，八阶以内导数至多付出所写的多项式。

**第二行。** 在全和中测试 $`1,w,w^2/2`$。前两项由每一侧除数莫比乌斯和为零而消失，第三项由 [024 式 (3)](024-collapse.md) 给出 $`R(m)/m`$，只差素数高次幂与非互素素数对的幂次误差。对去掉的 $`1-\chi`$ 部分，用 030 式 (6)，只剩 $`a,b\le m^{1/4}`$ 的光滑短权 $`\Psi`$。在此 $`w\ge3/2`$。用 024 第 3 节的两个莫比乌斯矩，三个主项依次是 $`0,0,\mathfrak S(m)`$。具体地，只依赖一侧的项先在另一侧用零次矩。混合项 $`uv`$ 在归一化后对应 $`\log a\log b`$，先求 $`a`$，再求 $`b`$，用 [016 式 (5)](016-paired.md) 的两行。短权在 $`[0,1/5]`$ 为 1，余下的光滑过渡由 030 式 (7) 分部求和吸收。

**第三行的短权。** 对 $`(1-\chi)e^{-sw}`$ 同样用 030 式 (6)，余项可取任意对数精度，因为 $`s\le U`$，所需固定阶导数只损失 $`H^{o(1)}`$。短权部分用第一行的反演方法，在 $`\Psi`$ 的支撑上有 $`w\ge3/2`$。故只需将 $`\mathcal T_m(e^{-sw})`$ 和 $`C_m(s)`$ 对照。

**第三行的互补除数。** 若 $`x`$ 平方自由，用 $`d=x/a`$ 得

```math
\sum_{a\mid x}\mu(a)e^{-s(1-v_a)}
=e^{-s(1-v_x)}\lambda(x)A_{s,m}(x),\qquad v_a=\frac{\log a}{H_m}.
\qquad (4)
```

对一般 $`x`$，左边的绝对值仍不超过 $`A_{s,m}(x)`$。事实上写 $`b_x=\prod_{p\mid x}p`$，左边正好为 $`(-1)^{\omega(x)}e^{-s(1-v_{b_x})}A_{s,m}(x)`$。因此只须在非负乘积权下控制例外。

这里补充 030 式 (3) 的一个细节。对 $`0\le f(p),g(p)\le1`$，该上界去掉互素要求后仍成立。照原证明按不同素数提取 $`D`$。若 $`p\mid m`$ 且 $`p\mid xy`$，必同时整除两侧，只有一个归属，指定后筛选的损失为 $`(1-1/p)^{-1}`$。于是对 $`p>2`$，新欧拉乘积中的 $`f(p)g(p)/(p-1)`$ 不超过原上界里的 $`(f(p)+g(p))/(p-2)`$，两者带相同的额外幂。$`p=2`$ 的因子有界。指定的同余条件仍给模 $`D`$ 的一个类，剩余不同素数的权至多为 1。

- 若一侧有 $`p\le H_m^8`$，该因子至多 $`8s\log H_m/H_m`$。对所有这类素数把乘积权的因子改成平方根，同时在外面保留一个平方根的上界。上筛指数中小素数的新增部分为 $`O(\sqrt{s(\log H_m)/H_m})`$，由 $`\sum_{p\le X}\sqrt{\log p}/p\ll\sqrt{\log X}`$ 得到，后者可按对数二进分段。其余素数用 $`\min(1,sv_p)`$，两端合计的指数至多 $`2\log(1+s)+O(1)`$。总损失为 $`H^{-1/2+o(1)}`$。
- 对 $`p>H_m^8`$，若平方整除一侧，或同时整除两端，数对个数分别为 $`O(m/H_m^8)`$ 和 $`O(m H_m/H_m^8)`$。后一项只需数 $`p\mid m`$。按权至多为 1 处理，乘回 $`H_m^2/m`$ 后仍足够小。
- 有一端小于 $`m/H_m^8`$ 时直接删去。其余点在 (4) 两端额外出现的指数因子之积与 1 只差 $`O(s\log H_m/H_m)`$。由上述上筛，全部非负质量为 $`O(h(1+s)^2)`$。

这就证明了 (3)，同时说明可把 $`C_m`$ 中两个符号一起换成 $`\mu`$。以下步骤也适用于这一版本。

## 3. 从离散参数到一整段

令 $`F(z)=\mathcal B_n F_m(z)`$，即先按 $`m`$ 组成一列再作同一线性组合。系数绝对值之和不超过 2。写

```math
G(z)=\frac{F(z)-F(0)-zF'(0)}{z^2},
\qquad G(0)=F''(0)/2.
```

由 (3) 和单位圆上的最大模原理，

```math
|G(z)|\ll h(1+|z|)^8 e^{\kappa\max(0,-\Re z)},\qquad
G(0)=\mathcal B_n D+O(H^{-1}).
\qquad (5)
```

假设 (1) 左侧成立。因为 $`e^U=h^{262144}=H^{o(1)}`$，(3) 允许在每个节点乘 $`e^{s_j}`$。于是 $`P(z)=e^zG(z)`$ 在这些节点的模至多 $`O(h^4)`$。这里短权项乘后还保留 $`e^{-s_j/2}`$，而且 $`\ell`$ 最终大于 1。

在 $`|z|=2U`$ 上由 $`\kappa<1`$ 得 $`|P|\ll h(1+U)^8e^{2U}`$。在零点作泰勒展开，截到次数 $`N-1`$。在 $`[0,U]`$ 上由 Cauchy 估计，余项至多

```math
O\left(h(1+U)^8e^{2U}2^{1-N}\right)=o(1).
```

将此多项式在 $`[\ell,U]`$ 上用 $`N`$ 个节点插值。映到 $`[-1,1]`$ 后第 $`j`$ 个基函数为 $`T_N(t)/((t-t_j)T_N'(t_j))`$，其中 $`T_N(\cos\theta)=\cos(N\theta)`$，$`t_j`$ 是相应的根。由 $`|\sin(N\theta)|\le N|\sin\theta|`$，有 $`\sup|T_N'|\le N^2`$，而 $`|T_N'(t_j)|\ge N`$。中值定理给出每个基函数的模至多 $`N`$。故在整个区间上有 $`|P|\ll N^2h^4`$。在 $`[0,\ell]`$ 上直接用 (5) 得 $`|P|\ll h^2(1+\ell)^8`$。

## 4. 从实线到圆周

取 $`B=C h^4(1+U)^8`$，绝对常数 $`C`$ 充分大。于是 $`|G(s)|\le Be^{-s}`$ 对 $`0\le s\le U`$ 成立。由 (5)，半径 $`U`$ 以内的右半圆盘上 $`|G|\le B`$，左半圆盘上 $`|G(z)|\le B e^{-\kappa\Re z}`$。

在第一象限、$`|z|< U`$，使用正的调和函数

```math
b(z)=2U\,\Im\frac{z^2}{U^2-z^2}.
```

它在两条坐标轴上取零，在外圆弧 $`z=Ue^{i\theta}`$ 上等于 $`U\cot\theta\ge U\cos\theta`$。因此

```math
\log |G(z)|\le\log B-\Re z+b(z).
\qquad (6)
```

具体可对 $`G(z)\exp(z+2iU z^2/(U^2-z^2))`$ 用最大模原理。极点所在的边界点 $`z=U`$ 从内部取上极限，由 $`b\ge0`$ 及 $`|G(U)|\le Be^{-U}`$ 可知仍不超过 $`B`$。其余边界直接满足要求。第四象限由共轭对称得到同一界。

在内圆 $`z=re^{i\theta}`$ 的第一象限，

```math
b(z)=\frac{2r^2}{U}\frac{\sin(2\theta)}
 {|1-(r/U)^2 e^{2i\theta}|^2}
\le \frac{2r^2}{U(1-(r/U)^2)^2}\sin(2\theta).
```

右半圆使用 (6)，左半圆使用 (5)。因 $`\cos\theta`$ 与 $`\sin(2\theta)`$ 在 $`[0,\pi/2]`$ 上的积分都为 1，$`\log|G|`$ 的次平均值不等式给出

```math
\log|G(0)|
\le\log B-\frac r\pi
\left(1-\kappa-\frac{2}{256(1-1/256^2)^2}\right).
\qquad (7)
```

若 $`G(0)=0`$，结论直接成立。括号内大于 $`1/60`$，所以减去的量大于 $`1024\ell/(60\pi)`$。用 $`\pi<4`$ 已有 $`1024/(60\pi)>4+1/5`$，而 $`\log B=4\ell+O(\log(1+\ell))`$。于是 (5) 给出 (1)。

这个论证用到了整个圆周上的增长率。若只能把 $`w`$ 限在 $`[0,1]`$，(7) 中的 $`1-\kappa`$ 就会消失。[023](023-hyperbola.md) 越过平方根的那一点余量，在这里使正实轴上指数为 1 的检验成为可能。

## 5. 检验还差多少

用 (3) 中的非负质量界，只得到 $`|C_m(s)|\ll h(1+s)^2`$。而在靠近 $`U`$ 的节点，(1) 要求移位差至多 $`h^4e^{-s_j}`$，这需要实质的奇偶消去。[030 第 6 节](030-exponential.md) 的模型经两侧反射后为

```math
e^{-2s}M_\theta(-s,-s)=s^2 e^{-2s}+\theta s^2 .
```

该式按奇异级数归一化。相关系数不为零时，第二项不会指数衰减。原先无法排除的模型，现在能由检验识别，但模型没有证明真实的相关估计。下一步需要分析在这些参数下，双侧符号有无可用的算术消去。

[ParityTransfer.lean](../lean/ParityTransfer.lean) 使用 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ParityTransfer.lean
```

| 定理 | 核验范围 |
| --- | --- |
| BOC.ParityTransfer.reflect | 平方自由数上的互补除数反射，允许任意实值测试函数 |
| BOC.ParityTransfer.arc | 归一化外圆弧上调和函数的代数下界 |
| BOC.ParityTransfer.distance | 内圆分母的代数下界 |
| BOC.ParityTransfer.quadrant | 两个三角函数线性组合的象限积分 |
| BOC.ParityTransfer.budget | (7) 的减项严格大于四倍三重对数 |

上筛、导数近似、插值、最大模与次平均值的应用、(1) 和 (2) 均为纸面推导。原题未证。
