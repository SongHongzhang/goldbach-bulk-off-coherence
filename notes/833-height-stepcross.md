# 833 · 不同试除宽度的交叉项与弧外绝对积分

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepCross.lean)

[832](832-height-stepcommon.md) 的两个因子可以独立选宽。下面证明，换宽能保留辅助弧内的抵消，但把弧外乘积差整体取绝对值仍然损失一个对数因子。这对两端独立作凸组合也成立。

## 1. 一张有序矩阵

沿用 832 的 $`X,H=\log(4X),h=\log H,P,E_d,\kappa_d`$，以及辅助弧 $`\mathcal V`$ 和 $`Q=\lfloor\exp(\alpha\sqrt H)\rfloor`$。偶数 $`X\le n< 2X`$ 固定，$`m`$ 是有符号步数。记

```math
 \Delta C=C(n)-\mathbb A_s C(n+s),\qquad
 W(\xi)=1-K_n(\xi)=1-\mathbb A_s e(s\xi)\in[0,2].
```

左端保留 $`P,E_d`$ 的支撑，右端保留 $`P,E_b`$ 的支撑，两个宽度各在 $`[0,H/8]`$。对和为 $`v`$ 的每个有序候选，记素性为 $`a_1,a_2`$，计入自环。记 $`R(v)`$ 为同素性对数，$`T`$ 是所有邻点候选总数。沿用 832 的距离一两点直和，第一点整行读中心的 $`\sqrt{4m+1}(a_1+a_2-1)`$ 和邻点的 $`2(a_1-a_2)`$，另一点不动。括号的平方互补，故尺度 $`\log_2 m`$ 的二进局部指数值减 $`T/m`$ 正好是 $`\Delta R`$。将实高度的二倍指数减 $`4T`$ 再除以 $`4m`$ 则多 $`R(n)/(4m)`$。

置 $`B=E_d*E_b-\kappa_d\kappa_b P*P`$。同素性恰有双素数、双合数两种，双合数计数可用最宽支撑的自卷积上界。按 [827 第 2 节](827-height-stepwidth.md) 和 [712 第 4 节](712-height-magpiejay.md) 换权，并扣实际主弧，

```math
 U_{d,b}=\frac{H^2\Delta R}{n(1+\kappa_d\kappa_b)}-\frac{M_n}n,\qquad
 U_{d,b}-\frac{J(n)}n=
 \frac{\Delta B}{n(1+\kappa_d\kappa_b)}+O(h^2/H). \qquad (1)
```

实读数的额外代价为 $`O(h/H)`$，也能用。两个宽度的次序影响候选本身，不影响交换求和后的同素性对数。

## 2. 两端的例外项

正指数 Fourier 和用帽号表示。对全部宽度一致有

```math
 \boxed{\int_{\mathcal V}
 \left|\widehat E_d\widehat E_b-\kappa_d\kappa_b\widehat P^2\right|
 \ll X/\sqrt H.} \qquad (2)
```

在 832 第 3 节的每条弧上置 $`x=A_qI_1(1),y=C_{q,u_0}I_\beta(1)`$，无例外时取 $`y=0`$。由 [831 式 (2)](831-height-stepthin.md) 和 832 的范围选择，$`\widehat P=x-y`$ 加指数小的误差，$`\widehat E_d=\kappa_d(x+y)+D_d`$。这里的指数小指在辅助弧上二次范数至多 $`O(\sqrt X\exp(-c\sqrt H))`$，$`c>0`$。对 $`D_d`$ 还需计入密度差。

把 [827 第 3 节](827-height-stepwidth.md) 的密度写成 $`g_d(Xt)`$。对 $`0< t\le3`$ 有

```math
 |g_d(Xt)-\kappa_d|\ll(1+|\log t|)/H.
```

在 $`t\ge e^{-H/4}`$ 时，它是下式的正部，

```math
 \log\frac{H/2+d+\log(t/2)}{H/2-d-\log 2}.
```

分子分母都与 $`H`$ 同阶，取正部不会扩大与非负常数的差。更小的 $`t`$ 用有界性。故 $`7/8\le\nu\le1`$ 时，由 $`t^{-1/4}(1+|\log t|)^2`$ 在零附近可积，Plancherel 给出 $`\|I_\nu(g_d-\kappa_d)\|_2\ll\sqrt X/H`$。

又有 $`\sum_{j\le Q}1/\varphi(j)\ll\log(2Q)`$，将 $`j/\varphi(j)`$ 展成 $`\sum_{r\mid j}\mu^2(r)/\varphi(r)`$ 即得。对例外导子 $`f`$ 用 $`\varphi(fj)\ge\varphi(f)\varphi(j)`$。事实上，$`G_{fj}(u_0)`$ 只在 $`(j,f)=1`$ 且 $`j`$ 平方自由时才可能非零。对单位条件中与 $`f`$ 互素的素因子作容斥，未被除掉的倍数若仍大于一，则按模 $`f`$ 分组后内层加性和为零。故只能除掉整个 $`j`$，余下本原 Gauss 和模长 $`\sqrt f`$。由 Mertens 乘积，

```math
 \sum_{q,u_0}|C_{q,u_0}|^2
 \le\frac f{\varphi(f)}
 \prod_{\substack{p\le Q\\p\nmid f}}\left(1+\frac1{p-1}\right)
 \ll\log(2Q).
```

这里 $`f\le Q`$，更大时无此项。$`A_q`$ 的平方和有同阶上界，$`|A_q C_{q,u_0}|`$ 的和则再省 $`1/\sqrt f`$。于是

```math
 \|D_d\|_{2,\mathcal V}^2\ll XH^{-3/2},\qquad
 \|x\|_{2,\mathcal V}^2+\|y\|_{2,\mathcal V}^2\ll X\sqrt H.
```

特别地，固定 $`0< \delta< 1/8`$，对 $`d,b\ge\delta H`$，两个归一和 $`\widehat E_d/\kappa_d,\widehat E_b/\kappa_b`$ 之差在弧内的平方积分 $`\ll_\delta XH^{-3/2}`$。在 (2) 中，含 $`D`$ 的积用 Cauchy，余下主部正好是 $`4\kappa_d\kappa_b xy`$。其绝对积分 $`\ll X\log(2Q)/\sqrt f`$，由 832 的 Siegel 界足够。这样得到 (2)。

弧外和的上界仍为 $`O(XQ^{-1/5})`$。按 832 第 4 节取二维网格，网点数 $`O(H^4)`$，所有步及中心的弧外系数超过 $`X/H`$ 的例外合计 $`O(XH^9 Q^{-2/5})`$。网点间只夹逼未归一的 $`E_d*E_b`$，$`\kappa_d\kappa_b`$ 的变化乘 $`P*P`$ 至多 $`O(Xh/H^2)`$。所以除 $`O(X\exp(-c\sqrt H))`$ 个偶数外，(1) 左边的差对全部宽度同时为 $`O(1/\sqrt H)`$。这没有给出 $`J(n)/n`$ 自身的符号。

## 3. 弧外保留的内积

下文只用 $`\delta H\le d_i\le H/8`$。令 $`Z_i=\widehat E_{d_i}/\kappa_{d_i}`$，$`Z_0=\widehat P`$，$`t_i=1/\kappa_{d_i}`$。在 $`\mathcal V^c`$ 上以 $`W\,d\xi/(3XH)`$ 作测度，记内积为 $`\langle\ ,\ \rangle`$，第一端线性。则逐项一致有

```math
 \boxed{\langle Z_i,Z_j\rangle=\min(t_i,t_j)+o(1),\quad
 \langle Z_0,Z_0\rangle=1+o(1),\quad
 \langle Z_0,Z_i\rangle=o(1)\quad(i,j>0).} \qquad (3)
```

先在全圆去掉 $`W`$。由套叠，未归一的双因子权内积是较窄支撑上的 $`\log^2 z`$ 和。由 831 模一前缀及第 2 节密度差，$`\sum E_d=3X\kappa_d+O(X/H)`$。再乘一个对数可换成 $`H`$，误差 $`O(X)`$，对前缀分部求和即得。素数端同理，异类支撑不交。

乘回 $`W`$，附加项为非零平移相关的平均。对任何一步，两位置都无小于等于 $`\lfloor X^{1/16}\rfloor`$ 的素因子，除非其中一个是小素数，此例外耗 $`O(X^{1/16}H^2)`$。依 [003 第 2 节](003-energy.md) 对位置和加步后的位置作两点筛，每个奇素数禁两类，因为步为正负二幂。故可选位置 $`O(X/H^2)`$ 个，总权 $`O_\delta(X)`$。最后扣掉弧内部分，由第 2 节平方积分界至多花 $`O_\delta(X\sqrt H)`$。这证明 (3)。

## 4. 哪些加权也不能直接取绝对值

记 $`t_*=\min_i t_i\ge1/\log(5/3)>1`$。取实系数 $`a_i,b_i`$ 各自和为一，绝对值和有界，记 $`F=\sum a_i Z_i,G=\sum b_i Z_i`$。由模长相乘和 (3)，

```math
 \frac{1}{3XH}\int_{\mathcal V^c}W|FG-Z_0^2|
 \ge\left|\sum_{i,j}a_i b_j\min(t_i,t_j)\right|-1-o(1). \qquad (4)
```

确实，先扣 $`|Z_0|^2`$，再用 $`|FG|=|F\overline G|`$。两端独立取凸组合时，右边至少 $`t_*-1-o(1)`$。两端取同一有符号组合时也成立，因为二次型为

```math
 \int_0^\infty\left(\sum_{i:t_i\ge u}a_i\right)^2du\ge t_*.
```

特别地，单对宽度时 (1) 的弧外误差若整体取绝对值，还要乘 $`\kappa_d\kappa_b/(1+\kappa_d\kappa_b)`$ 再除以 $`n`$。结果至少是 $`H`$ 的正常数倍，无法用于 832 式 (5) 的固定预算。

更一般地，实系数 $`w_{ij}`$ 总和一、绝对值和有界，写 $`Z_i=T+D_i'`$，其中 $`T`$ 取达到 $`t_*`$ 的一项。用 $`\overline T/T`$ 乘 $`\sum w_{ij} Z_i Z_j-Z_0^2`$ 再积分取实部，零点处乘一。常数部分给 $`\|T\|^2`$，线性部分由 (3) 是 $`o(1)`$。对余下的积用 Cauchy，故相同的归一绝对积分至少是

```math
 t_*-1-\sum_{i,j}|w_{ij}|\sqrt{(t_i-t_*)(t_j-t_*)}-o(1). \qquad (5)
```

各式允许项数随 $`X`$ 增长。不能把任意核的第二端直接取共轭，(5) 也可能不为正。下一步检验只给定 (3) 的二阶信息时能推出的最佳下界。即使绝对积分很大，指定中心乘 $`e(-n\xi)`$ 后的实部仍可能很小。

**核验。** 一般估计为纸面推导。Lean 辅助核验归一、交叉项展开、夹逼、模长、相位和两层二次型。有限实验核对 1,136,716 个候选、7,680 次有理数比较和 16 组全圆离散 Fourier 内积。
