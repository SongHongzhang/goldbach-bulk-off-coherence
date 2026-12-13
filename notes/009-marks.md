# 009 · 把次弧系数转成稀疏的带符号合数对

2026-12-14 · [题面](../README.md) · [主弧公式](001-multiples-of-six.md) · [截断](007-clip.md) · [Lean 有限恒等式](../lean/Mark.lean)

**纸面归约。** 令 $`H=\log n`$，$`h=\log H`$，$`n`$ 是充分大的偶数。下面给出两组显式整数权 $`B_0,B_m`$，使每个偶数 $`|m-n|\le\sqrt n`$ 都满足

```math
R(m)-M(m)=H^2 C(m)+o(n),\qquad
C(m)=\sum_{x+y=m} B_0(x) B_m(y).
```

误差一致。这里 $`R,M`$ 分别是题面的全圆和主弧系数，$`B_0`$ 中的 0 表示把平均值调至接近零。两组权只支撑在 $`(\sqrt n,n]`$ 中的合数上，并且都去掉了带小素因子的数。还会有一段连续的素因子个数完全不贡献。包括权重大小在内，有

```math
\sum_{x+y=m}|B_0(x)B_m(y)|
\ll \frac{n\mathfrak S(m)h^2}{H^2}.
```

这是整数权，所以同一上界也控制非零有序对的数目。由 [007](007-clip.md)，

```math
J=H^2(C(n)-AC)+o(n).
```

$`A`$ 对 $`n\pm 2^j`$ 作对称平均，$`C(m)`$ 的第二组权随 $`m`$ 改变。**还缺逐偶数的带符号下界。** 上面的绝对值估计本身达不到原题常数。

[讨论 5351](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5351) 已提出从两端粗合数计数入手。这里改用区间内不同素因子的个数，以两个可以独立移动的筛选上限抵消原主弧。权有正负，不要求合数平方自由，也没有把中心补成完整奇异级数。

## 1. 改变两端权重的选择

记 $`I=(\sqrt n,n]\cap\mathbb Z`$，令 $`a(x)=H\mathbf 1_{x\in I,\ x\text{ prime}}`$。由 [003 第 2 节](003-energy.md) 的换权估计，$`(a*a)(m)=R(m)+o(n)`$。这里额外删掉一端不超过 $`\sqrt n`$ 的对至多损失 $`2\sqrt n H^2`$。星号表示整数上的加法卷积。

记 $`T(v)`$ 为 001 中的截断 sinc 平方积分，$`c_q(m)`$ 为 Ramanujan 和，定义

```math
D_m=\sum_{q\le Q}\frac{\mu^2(q)c_q(m)}{\varphi(q)^2}T(Q/q).
```

于是 $`M(m)=nD_m+o(n)`$。再令

```math
W=\prod_{p\le\sqrt H}p,\quad Z=W/\varphi(W),\quad
S_W(m)=Z^2\prod_{p\mid W}(1-\nu_p(m)/p),
```

其中 $`p\mid m`$ 时 $`\nu_p(m)=1`$，其余情形为 2。由切比雪夫界与 [Mertens 估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，$`W=n^{o(1)}`$，$`Z\asymp h`$。对偶数 $`m`$，

```math
1\ll S_W(m)\le Z,\qquad |D_m|\ll S_W(m).
```

后一界可将 Ramanujan 和逐项取绝对值后用欧拉乘积控制。整除 $`m`$ 的素数给出因子 $`p/(p-1)`$，其余因子至多 $`1+1/(p-1)^2`$。与 $`S_W(m)`$ 比较，未整除的奇素数部分之比有界。超过 $`\sqrt H`$ 且整除 $`m`$ 的素数倒数和有界，在 $`(\sqrt H,H]`$ 用 Mertens 估计，在 $`H`$ 以上用 $`\sum_{p\mid m}\log p\le\log m`$。

我们要构造在 $`I`$ 内每个素数上都等于 $`H`$ 的权 $`V_u`$。期望的两类卷积为

```math
(a*V_u)(m)=nS_W(m)u+o(n),\qquad
(V_u*V_v)(m)=nS_W(m)uv+o(n).
```

这样展开 $`(a-V_u)*(a-V_v)`$ 就扣去了系数 $`u+v-uv`$。若限制两端相同，只能得到 $`2u-u^2\le1`$。分开之后可直接取

```math
u=0,\qquad v=b_m=D_m/S_W(m).
```

只要能对有界参数完成构造，就能保留整个原主项，不必额外证明 $`b_m\le1`$。

## 2. 怎样让素数与连续多类合数同时消失

设 $`k`$ 为正偶数，$`r=k-1`$。取一段标记素数 $`\mathcal P_u`$，记 $`t_u(x)`$ 为其中整除 $`x`$ 的不同素数个数。定义

```math
P_r(t)=\sum_{j=0}^r(-1)^j\binom tj,\qquad
V_u(x)=H\mathbf 1_{x\in I,\ (x,W)=1}P_r(t_u(x)).
```

标记素数全小于 $`\sqrt n`$，故 $`I`$ 内的素数没有标记。由 Pascal 公式，$`P_r(0)=1`$，正整数 $`t`$ 上有 $`P_r(t)=-\binom{t-1}{r}`$。因此 $`(a-V_u)/H`$ 在素数上为零，在与 $`W`$ 互素的区间内合数上的值如下。

| 不同标记素因子个数 | 整数权 |
| --- | --- |
| $`t=0`$ | $`-1`$ |
| $`1\le t\le r`$ | $`0`$ |
| $`t\ge k`$ | $`\binom{t-1}{r}`$ |

其他位置一律为零。对 $`u=0`$ 和 $`u=b_m`$ 分别取上述残差，得到 $`B_0`$ 和 $`B_m`$。最简单的情形是 $`P_1(t)=1-t`$。提高奇数次数可以消掉更多类，必须同时检查留下的二项式权有多大。

## 3. 用移动上限调节平均值

在 $`Y=H^{20}`$ 以上、$`n^{1/(12k)}`$ 以下选取从小到大的素数前缀 $`\mathcal P`$。记

```math
\lambda=\sum_{p\in\mathcal P}\frac1p,\qquad
\sigma_j=\sum_{\substack{D\subseteq\mathcal P\\ |D|=j}}\prod_{p\in D}\frac1p,\qquad
E_r=\sum_{j=0}^r(-1)^j\sigma_j.
```

对每个固定有界范围内的 $`u`$，我们要取到

```math
E_r=\frac{Zu}{H}+O(H^{-18}),\qquad \sigma_k\ll h^2/H.
```

**选次数。** 令 $`l=h-2\log h-10`$。取满足 $`e^l l^k/k!\ge100`$ 的最大正偶数 $`k`$。由 $`\log k!=k\log k-k+O(\log k)`$，充分大时 $`2h\le k\le6h`$。事实上 $`k/h\to c`$ 时，这个比值的对数除以 $`h`$ 趋于 $`1+c(1-\log c)`$，在 2 和 6 处异号，且过了 $`l`$ 后比值递减。由 $`k+2`$ 不合格，$`e^l l^k/k!\le 10^4`$。所有备选素数的倒数和为

```math
h-\log(12k)-\log(20h)+o(1)>l,
```

故前缀能跨过 $`l-20`$ 和 $`l`$，每步增量至多 $`1/Y`$。

**检查两端符号。** 有

```math
0\le \sum_{j\ge0}\left(\lambda^j/j!-\sigma_j\right)
=e^\lambda-\prod_{p\in\mathcal P}(1+1/p)
\ll e^\lambda/Y.
```

逐项非负来自展开幂时允许素数重复，末步用 $`\sum_{p>Y}p^{-2}\ll1/Y`$。于是 $`E_r`$ 可用 $`e^{-\lambda}`$ 的 $`r`$ 次 Taylor 多项式逼近，误差 $`O(H^{-19})`$。在 $`l-20\le\lambda\le l+1/Y`$，从第 $`k`$ 项开始的交错尾为正，介于

```math
\left(1-\frac{\lambda}{k+1}\right)\frac{\lambda^k}{k!}
\quad\text{和}\quad\frac{\lambda^k}{k!}
```

之间。第一个跨过 $`l-20`$ 的前缀满足 $`e^\lambda\lambda^k/k!\le10^4 e^{-20+o(1)}`$，所以 $`E_r`$ 为正且至少为常数倍的 $`h^2/H`$。跨过 $`l`$ 时同样量级的负值已经出现。目标值 $`Zu/H`$ 只有 $`O(h/H)`$。

**逐个加入素数。** 加入 $`p`$ 使 $`E_r`$ 改变 $`-E_{r-1}/p`$，右侧用旧前缀。绝对值至多 $`e^\lambda/Y`$。取上述两端之间第一次不高于目标值的前缀即可，无需假设单调性。并且 $`\sigma_k\le\lambda^k/k!\ll h^2/H`$。

## 4. 两类卷积的误差

令 $`\mathcal D_u`$ 为由 $`\mathcal P_u`$ 中至多 $`r`$ 个不同素数组成的所有乘积，含 1。于是

```math
P_r(t_u(x))=\sum_{d\in\mathcal D_u,\ d\mid x}\mu(d).
```

每个 $`d\le n^{1/12}`$，系数的绝对值为 1。以下 $`x,y`$ 都落在 $`I`$，且 $`x+y=m`$。任意一端的可用区间长度均为 $`n+O(\sqrt n)`$。

**素数与周期权。** 对 $`(a*V_u)(m)`$ 展开 $`\mathbf1_{(y,W)=1}`$ 和上面的除数和。对 $`s\mid W`$、$`d\in\mathcal D_u`$，需要 $`x\equiv m\bmod sd`$。若 $`(sd,m)>1`$，因为 $`x`$ 是大于 $`\sqrt n`$ 的素数且 $`sd<\sqrt n`$，该项为空。其余模数互不重复，因为 $`s,d`$ 的素因子范围不交。模数至多 $`n^{1/12+o(1)}`$，故可用 [Kumchev 讲义引言定理 3 的 Bombieri–Vinogradov 估计](https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf#page=11) 对两个端点取差，乘 $`H^2`$ 后总误差仍为 $`o(n)`$。

主项的 $`s`$ 部分是 $`\prod_{p\mid W,\ p\nmid m}(1-1/(p-1))=S_W(m)/Z`$。标记部分为

```math
\sum_{d\in\mathcal D_u,\ (d,m)=1}\frac{\mu(d)}{\varphi(d)}
=E_r+O(H^{-17}).
```

将 $`1/(p-1)`$ 换成 $`1/p`$、恢复整除 $`m`$ 的标记素数，按绝对值展开后的代价至多为常数倍的

```math
e^\lambda\left(\sum_{p>Y}p^{-2}
+\sum_{p\mid m,\ p>Y}p^{-1}\right)\ll H^2/Y .
```

最后，区间上 $`1/\log t`$ 的积分等于 $`n/H+O(n/H^2)`$，由分部积分及端点范围可得。故

```math
(a*V_u)(m)=H^2\left(\frac nH+O(n/H^2)\right)
\frac{S_W(m)}Z\left(\frac{Zu}H+O(H^{-17})\right)+o(n)
=nS_W(m)u+o(n).
```

**两个周期权。** 对 $`V_u*V_v`$，先在模 $`W`$ 上只保留两端都互素的剩余类，密度为 $`S_W(m)/Z^2`$。对标记乘积 $`d,e`$，附加条件 $`d\mid x,e\mid m-x`$ 的密度为

```math
\frac{(d,e)}{de}\mathbf 1_{(d,e)\mid m}.
```

中国剩余定理给出的取整总误差至多 $`O(H^2Wn^{1/6})=o(n)`$，其中 $`W`$ 是逐类计数的代价。

将附加密度换成 $`1/(de)`$ 时，只需看共有标记素因子的项。对不整除 $`m`$ 的共有素数 $`p`$，用独立密度的代价 $`1/p^2`$。对整除 $`m`$ 的共有素数，实际密度中的因子为 $`1/p`$。指定一个共有素数后，放开其余素因子的个数限制，所有其他局部选择之和至多

```math
\exp\left(\lambda_u+\lambda_v+
\sum_{p\mid m,\ p>Y}1/p\right)\ll H^2
```

的常数倍，对独立密度亦然。故换密度的绝对误差为 $`O(H^3/Y)`$，再乘 $`nH^2`$ 仍是 $`o(n)`$。其余求和分离成两个 $`E_r`$。将区间长度换成 $`n`$ 的误差也为 $`o(n)`$，因为换密度后的绝对系数和至多 $`O(H^2)`$。这证明了

```math
(V_u*V_v)(m)=nS_W(m)uv+o(n).
```

## 5. 剩余权重到底有多大

用非负多项式值控制 $`|P_r|`$。具体取

```math
L(t)=P_k(t)+\binom tk,\qquad |P_r(t)|\le L(t).
```

对 $`t\ge1`$，这由 $`P_k(t)=\binom{t-1}k`$ 和 Pascal 公式得到，$`t=0`$ 时取等号。$`L`$ 的除数展开至多用 $`k`$ 个标记素数，仍有 $`d\le n^{1/12}`$，每项系数绝对值至多 2。独立密度下它的均值为

```math
E_r+2\sigma_k\ll h^2/H.
```

在合数上可用 $`\mathbf 1_{(x,W)=1}L(t_u(x))`$ 控制残差绝对值，在素数上残差已为零。对两个上界重复第 4 节的中国剩余定理计算，去掉外面的 $`H^2`$，得到绝对权重和至多

```math
O\left(\frac{nS_W(m)}{Z^2}\frac{h^4}{H^2}
+ Wn^{1/6}+\frac{nH^3}{Y}\right)
\ll \frac{n\mathfrak S(m)h^2}{H^2}.
```

最后用了 $`S_W(m)\ll\mathfrak S(m)`$，因为缺少的局部因子中小于 1 的部分有正的绝对下界。这就同时验证了支撑和权重的估计。

## 6. 还差哪一步

对某个固定 $`\eta>0`$，若能证明每个充分大的偶数都满足

```math
C(n)-AC\ge(-1/1152+\eta)n/H^2,
```

就能推出原题。仅对第 5 节取绝对值会丢掉符号，连 $`h^2`$ 的损失都没有消除。合数对中，两端同属零标记类或同属多标记类时贡献为正，只有一端属于多标记类时贡献为负。这里没有证明混合配对足够少。

下一个检验是让两端共用同一个截点。对有限支撑的 $`f`$，令 $`R_f=f*f`$，把一个坐标平移 $`d`$ 便有

```math
2R_f(n)-R_f(n+d)-R_f(n-d)
=\sum_x(f(x+d)-f(x))(f(n-x-d)-f(n-x)).
```

第 1 节中自由选择的第二个截点正是目前不能直接使用这个恒等式的地方。需要单独估计改变截点时新增的项。

## 核验范围

[Mark.lean](../lean/Mark.lean) 中 `BOC.Mark.zero_marks`、`many_marks`、`vanish` 和 `prime_vanish` 对应整数权及素数消失。`abs_cap` 和 `pair_cap` 证明第 5 节的逐项上界。`shifted_identity` 只验证第 6 节展开并换元之前的逐项代数，求和重排见纸面等式。Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，只用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Mark.lean
```

筛选上限的构造、素数分布、卷积误差和渐近归约均为纸面推导。原命题仍未证明。
