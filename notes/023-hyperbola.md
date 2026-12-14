# 023 · 在双侧莫比乌斯和里删掉一段大乘积

2026-12-14 · [题面](../README.md) · [前一篇](022-cyclic-split.md) · [Lean](../lean/Hyperbola.lean)

[022](022-cyclic-split.md) 把单个和数的缺口写成两项大能量之差。这里采用 [016](016-paired.md) 的另一种残差，它在两个坐标上都带有莫比乌斯符号。**对于每个和数，可以把两个小除数的乘积上限从量级 $`m`$ 降到 $`m^{37/38+\varepsilon}`$。** 消去在整个带符号的和上成立。

## 1. 命题与对原题的作用

固定 $`37/38<\kappa<1`$，$`H=\log m`$。记 $`\ell_x(d)=\log(\sqrt x/d)`$。令

```math
C_\kappa(m)=\sum_{x+y=m}\mu(x)\mu(y)
 \sum_{\substack{d\mid x,\ e\mid y\\ d\le\sqrt x,\ e\le\sqrt y\\de\le m^\kappa}}
 \mu(d)\mu(e)\ell_x(d)\ell_y(e).
```

变量均为正整数。记去掉乘积条件后的和为 $`C_1(m)`$。以下为纸面结果。对任意固定 $`A>0`$，有

```math
\boxed{C_1(m)-C_\kappa(m)\ll_{\kappa,A} m H^{-A}.}
\qquad (1)
```

甚至可以把第一层求和限制到任意共同区间 $`x\in I\subset(0,m)`$，估计对区间一致。

在 [016](016-paired.md) 的记号下，$`\mu(x)W(x)=E(x)-P(x)`$，因为 $`W=P+E`$，而 $`E`$ 仅在有偶数个素因子的平方自由合数上取非零值。故 $`4C_1=(E-P)*(E-P)`$。连同该文 (3)，对每个充分大的偶数有

```math
C_\kappa(m)=\sum_{p+p'=m}\log p\log p'-m\mathfrak S(m)
 +O_\kappa(mH^{-0.08}).
\qquad (2)
```

这里使用 (1) 并没有改善 (2) 中原有的误差指数。用 [004](004-truncation.md) 和 [007](007-clip.md)，在 $`n`$ 的各次移位上也使用相应和数自己的乘积截点，得

```math
J(n)=C_\kappa(n)-\frac1{2L_n}\sum_{j=1}^{L_n}
 \left(C_\kappa(n-2^j)+C_\kappa(n+2^j)\right)
 +n\mathfrak S(n)-M(n)+o(n).
\qquad (3)
```

取不同素数端点的代价见 [022 第 4 节](022-cyclic-split.md)。平移后 $`\mathfrak S(n+s)`$ 前的因子从 $`n+s`$ 换成 $`n`$ 的代价至多 $`O(\sqrt n\log\log n)`$。公式 (3) 仍需估计保留下来的带符号差。

## 2. 两次互补换元

在 (1) 的差中写 $`a=x/d,\ b=y/e`$。有精确恒等式

```math
\mu(x)\mu(d)=\mu^2(x)\mu(a).
```

若 $`x`$ 不平方自由，两边为零。否则 $`a,d`$ 互素且 $`\mu(d)^2=1`$。于是待估计的和成为

```math
\sum_{\substack{x+y=m\\ x\in I}}\mu^2(x)\mu^2(y)
 \sum_{\substack{a\mid x,\ b\mid y\\ x\le a^2,\ y\le b^2\\ xy>m^\kappa ab}}
 \mu(a)\mu(b)\log(a/\sqrt x)\log(b/\sqrt y).
\qquad (4)
```

因 $`d,e\le\sqrt m`$ 且 $`de>m^\kappa`$，有

```math
a,b>m^{\kappa-1/2},\qquad
ab< m^{2-\kappa},\qquad \max(a,b)< m^{3/2-\kappa}.
\qquad (5)
```

下界用 $`a\ge d,\ b\ge e`$，上界用 $`a=x/d,\ b=y/e`$。在新变量中，外面的两个符号都变成平方自由要求。接下来的关键是让 $`a,b`$ **同时**超过平方根时仍能控制取整。

## 3. 两个除数的取整估计

记 $`\tau`$ 为约数函数，$`[D,Q]`$ 为最小公倍数，写

```math
\Delta(D,Q;J)=
 \#\{x\in J\cap\mathbb Z:D\mid x,\ Q\mid m-x\}
 -\frac{|J|\mathbf1_{(D,Q)\mid m}}{[D,Q]},
```

其中 $`J\subset(0,m)`$ 为任意区间，$`|J|`$ 为长度。设两列系数分别在 $`D\asymp D_0,\ Q\asymp Q_0`$，绝对值至多为各自约数函数的固定次幂。允许任意固定对数幂损失，要求

```math
D_0Q_0\le m^{2-\kappa}H^{O(1)},\qquad
\max(D_0,Q_0)\le m^{3/2-\kappa}H^{O(1)} .
```

则存在 $`\sigma=\sigma(\kappa)>0`$ 使得

```math
\left|\sum_{D,Q}\alpha_D\beta_Q\Delta(D,Q;J)\right|
\ll m^{1-\sigma}.
\qquad (6)
```

### 3.1 保留第三个求和指标

取充分小的固定 $`\eta>0`$。把区间指示函数在 $`x/m`$ 的尺度上平滑到宽度 $`m^{-\eta}`$，得支撑在 $`(0,1)`$ 内的 $`w`$，各阶导数 $`\ll_j m^{j\eta}`$。可以向内缩，太短的区间直接用零函数。实际计数的总改变为 $`O(m^{1-\eta+o(1)})`$，因为每个整数点的两端都是正整数，所带除数权至多 $`m^{o(1)}`$。密度项也只付出这个量级，因为

```math
\sum_{D,Q\le m}\frac1{[D,Q]}
\le \sum_{g\le m}\frac1g\left(\sum_{u\le m/g}\frac1u\right)^2
\ll H^3.
```

先限 $`g=(D,Q)\mid m`$，置 $`D=gu,\ Q=gv`$，$`u\asymp U,\ v\asymp V`$，$`(u,v)=1`$。若 $`gUV\le m^{1-\eta}`$，每对计数的取整误差为 $`O(1)`$，直接相加即可。其余情形有 $`U,V\gg m^{\kappa-1/2-2\eta}`$。合并所有 $`g\mid m`$ 只损失 $`m^{o(1)}`$。

写 $`x=gu k`$，则 $`k\equiv(m/g)\bar u\bmod v`$。用 $`\widehat w(\xi)=\int w(t)e^{-2\pi i t\xi}\,dt`$，在此等差数列上 Poisson 求和。零频给出平滑密度，余下为

```math
\sum_{\substack{u,v\\(u,v)=1}}
\alpha_{gu}\beta_{gv}\frac m{guv}
 \sum_{j\ne0}\widehat w\left(\frac{jm}{guv}\right)
 e\left(\frac{jm\bar u}{gv}\right),\qquad e(t)=e^{2\pi i t}.
```

由分部积分，可把 $`|j|`$ 截到 $`J_0=m^{2\eta}gUV/m`$，损失至多 $`O(m^{-2})`$，所用导数阶数可依赖 $`\eta`$。分正负号再按 $`|j|\asymp Z`$ 分块。保留这个指标，应用 [Bettin–Chandee 定理 1](https://arxiv.org/pdf/1502.00769#page=2)，整数乘子为 $`\pm m/g`$。有

```math
\begin{aligned}
&\frac m{gUV}(UVZ)^{1/2}
 \left(1+\frac{mZ}{gUV}\right)^{1/2}
 \left((UVZ)^{7/20}(U+V)^{1/4}
       +(UVZ)^{3/8}(Z(U+V))^{1/8}\right)
 m^{O(\eta)+o(1)}
\end{aligned}
\qquad (7)
```

作为每块上界。这里取三列的二范数，第三列为区间指示。为恢复光滑权，用三次分部求和，定理同样适用于任意子长方体，因为可以在各列上截断。在三个尺度分别归一化后，$`UV/(uv)`$ 与其混合偏导有界，变换的自变量及相应混合偏导为 $`O(m^{2\eta})`$，$`\widehat w`$ 及前三阶导数由支撑和 $`|w|\le1`$ 一致控制。总损失至多 $`O(m^{6\eta})`$。定理中的任意小幂可预先取得小于 $`\eta`$。

### 3.2 指数核对

代入 $`Z\ll J_0`$，(7) 中大括号前的因子至多为 $`m^{1/2+O(\eta)}`$。若 $`D_0Q_0=m^p`$，$`\max(D_0,Q_0)=m^r`$，则 $`UVZ\ll m^{2p-1+2\eta}`$，$`Z(U+V)\ll m^{p-1+r+2\eta}`$。略去 $`O(\eta)+o(1)`$，两个指数上限分别为

```math
\begin{aligned}
\tfrac12+\tfrac7{20}(2p-1)+r/4
 &\le \tfrac{77}{40}-\tfrac{19}{20}\kappa,\\[3pt]
\tfrac12+\tfrac38(2p-1)+(p-1+r)/8
 &\le \tfrac{31}{16}-\kappa .
\end{aligned}
```

这里代入 $`p\le2-\kappa,\ r\le3/2-\kappa`$，对数幂归于 $`o(1)`$。两项均严格小于 1，第一项要求 $`\kappa>37/38`$。取 $`\eta`$ 足够小即得 (6)。

我们也检查了 [Pascadi 推论 4.8](https://arxiv.org/pdf/2611.34917#page=43)。本题乘子为 $`m/g`$，在 $`U,V`$ 同阶、$`Z`$ 与 $`gUV/m`$ 同阶的块上，该推论中的 $`\sqrt{(m/g)Z}/\max(U,V)`$ 可达常数量级。不能直接借用乘子为 1 时的节省。

## 4. 截点与平方自由条件

对 (4) 中两处平方自由要求采用

```math
\mu^2(x)=\sum_{r^2\mid x}\mu(r)
```

并截到 $`r\le H^K`$，另一端用 $`s\le H^K`$。有遗漏的整数对至多 $`O(mH^{-K})`$ 个，每对所有被加数的绝对值之和至多 $`O(H^2\tau(x)^2\tau(y)^2)`$。由柯西不等式和固定阶约数矩，先将 $`K`$ 取得充分大，代价 $`\ll mH^{-A}`$。固定 $`r,s`$ 后的实际模数为

```math
D=[r^2,a],\qquad Q=[s^2,b].
```

以公比 $`1+\rho`$ 的区间分别分割 (5) 中 $`a,b`$ 的范围，$`\rho=H^{-T}`$，$`T`$ 在 $`K`$ 之后选定。保留所有可能含贡献的格。每格两个上端点的积至多 $`(1+\rho)^2m^{2-\kappa}`$，故并入两个平方因子后仍满足 (6)。按 $`D,Q`$ 合并，各端的系数至多多出一个约数函数因子。必要时再分别分二进段。

### 4.1 一个格内共用同一区间

在一格内暂用 $`a,b`$ 的下端点代替它们在三个不等式 $`x\le a^2,\ y\le b^2,\ xy>m^\kappa ab`$ 中的数值。每个条件都给出一个区间，与 $`I`$ 相交后仍然如此。前两处真值可能发生变化的集合各在长度 $`O(\rho m)`$ 的区间内，因平方端点一旦都超过 $`m`$ 即无影响。第三处要求 $`x(m-x)`$ 落在宽 $`O(\rho m^2)`$ 的带中。抛物线两边分别得到长度 $`O(\sqrt\rho\,m)`$ 的区间，即使带包含顶点也成立。例如 $`x_1\le x_2\le m/2`$ 时，两个函数值之差至少为 $`(x_2-x_1)^2`$。

对这些边界区间，先以绝对值为系数用 (6)。密度的绝对和由

```math
\sum_{a,b\le m}\frac1{[[r^2,a],[s^2,b]]}
 \le\sum_{a,b\le m}\frac1{[a,b]}\ll H^3
```

控制。各格互不重叠，密度估计可以合并。故含两个对数权在内，总边界损失为 $`O(m\sqrt\rho\, H^{2K+5})`$ 加 $`m^{1-\sigma}H^{O_{T,K}(1)}`$。这也控制从连续密度恢复真实截点的误差。选 $`T`$ 足够大即可。这里先利用了边界区间对整格共同有效，若直接逐对取整，误差项的数量太多。

### 4.2 从计数换成连续密度

对格内固定区间，两个对数权的乘积展开成四项，每项由一个 $`a`$ 系数、一个 $`b`$ 系数和只依赖 $`x,m-x`$ 的权相乘。后者在 $`1\le x\le m-1`$ 上的上界与总变差均为 $`O(H^2)`$。分部求和后可直接用 (6)。整数求和可预先将 $`I`$ 限于 $`[1,m-1]`$。对所有格求和只损失固定对数幂。于是只需估计把 (4) 中的整除计数换成

```math
\frac{\mathbf1_{(D,Q)\mid m}}{[D,Q]}\,dx
```

之后的主项，保留真实的三个不等式，可显式附加 (5) 的单变量上下界。

## 5. 主项为什么消失

固定实数 $`x`$ 及 $`r,s,b`$，令 $`k=[r^2,Q]`$。若 $`(r^2,Q)\nmid m`$ 则贡献为零。对剩余项写 $`a=l c`$，其中 $`l=(a,k)`$。因 $`\mu(a)`$ 的存在，$`l`$ 是 $`k`$ 的平方自由因子，$`(c,k)=1`$。此时 $`[D,Q]=kc`$，相容性只取决于 $`l`$。具体地，新选入的素数若整除 $`Q`$ 而不整除 $`r`$，就必须整除 $`m`$。因此

```math
l/(l,r)\mid (m,Q).
```

对 $`l\le m^{1/10}`$，允许的 $`c`$ 构成一个区间，且 $`c\ge m^{\kappa-1/2-1/10}>m^{1/3}`$。由 [016 第 3 节](016-paired.md) 的互素莫比乌斯估计，

```math
\sum_{\substack{c\ \text{在此区间}\\(c,k)=1}}
 \frac{\mu(c)}c\log(lc/\sqrt x)\ll_N H^{-N}
```

对任意 $`N`$ 成立。具体地，将该文 (5) 第一行分别取 $`T=m`$ 与 $`m^{3/4}`$（这里 $`c\le a< m^{3/2-\kappa}`$）来得到无对数的前缀和估计，再用区间相减与分部求和。这里 $`k\le m^2`$。若用严格端点，改变一项至多 $`O(Hm^{-1/3})`$。乘回 $`1/k`$ 后，即使允许 $`\tau(k)`$ 个 $`l`$，对 $`r,s,b`$ 求和只损失固定对数幂，因为 $`k\ge b`$ 且 $`\tau(k)\le\tau(r^2)\tau(s^2)\tau(b)`$。

若 $`l>m^{1/10}`$，去掉 $`r,s`$ 的素因子后，$`j=l/(l,rs)`$ 满足

```math
j\mid m,\qquad j\mid b,\qquad j>m^{1/10}/H^{2K}.
```

固定 $`j`$ 至多有 $`\tau(rs)`$ 个 $`l`$。对 $`c`$ 用调和和上界，每个 $`l`$ 含两个对数权的代价 $`\ll H^3/b`$。最后

```math
\sum_{\substack{j\mid m\\j>m^{1/10}/H^{2K}}}
 \sum_{\substack{b\le m\\j\mid b}}\frac1b
 \ll H\sum_{\substack{j\mid m\\j>m^{1/10}/H^{2K}}}\frac1j
 \le m^{-1/10+o(1)}.
```

这一步使用了相容性，单用 $`j\mid b`$ 不够。合并两种情况后，对 $`x`$ 积分即得 (1)。

## 6. 还留下什么

可取 $`\kappa=0.974`$。剩余每对指标中至少一个不超过 $`m^{0.487}`$。写 $`x=du,\ y=ev`$，若同余条件相容，$`du+ev=m`$ 的整数解以步长 $`(e/(d,e),-d/(d,e))`$ 排列。全区间内的预期长度至少是 $`m^{1-\kappa}`$ 量级，但靠近 $`d^2+e^2=m`$ 的区间仍可能短。更重要的是，此处两个余因子同时带莫比乌斯符号，[014](014-parity.md) 的单侧消去无法直接应用。

[019](019-shapes.md) 的反相关模型也提示了限制。在一个坐标上，删去靠近平方根的除数区间后仍保留除数 1。因而大乘积段的消去不能直接给出整段的消去。下一步检查上述等差参数上两个线性式的相关，特别是能否保留对 $`d,e`$ 的平均。

## 7. 核验范围

[Hyperbola.lean](../lean/Hyperbola.lean) 以 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Hyperbola.lean
```

| 定理 | 已核验范围 |
| --- | --- |
| BOC.Hyperbola.complement | 任意自然数因子分解下的莫比乌斯符号变换 |
| BOC.Hyperbola.changeCut | 正互补因子下的严格乘积截点 |
| BOC.Hyperbola.sizes | 乘积和两个互补因子的上界 |
| BOC.Hyperbola.band | 二次函数一侧的带宽估计 |
| BOC.Hyperbola.budget | 两个三线性项的指数预算 |

Poisson 求和、三线性定理的应用、分格、主项消去和向原命题的归约均为纸面论证。本文未证明 (3) 所需的下界。
