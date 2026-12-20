# 832 · 用同一因子归一双素数和双合数的秩

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepCommon.lean)

[831](831-height-stepthin.md) 调整了邻点试除宽度，并从估计例外数的模数中删去了一些因子。这里改用同一宽度和一张仿射对角阵。保留可能的例外实特征，它在素数与双因子权中符号相反，但在两边的自卷积中，平方项的系数相同。由此能以更小的例外集把归一秩差接回真实积分。**这一步估计的是替换误差，仍须证明有向下界。**

## 1. 两点矩阵和目标

沿用 [827](827-height-stepwidth.md) 的 $`X\le n< 2X`$，$`X`$ 为二幂，$`n`$ 为偶数，$`H=\log(4X),h=\log H`$。在 $`[3,3X]`$ 保留奇素数以及两个都大于 $`w=\sqrt X e^{-d}`$ 的素数之积，允许平方。取 $`0\le d\le H/8`$，记

```math
 \kappa=\log\frac{1+2d/H}{1-2d/H}.
```

记 $`\rho_d(v)`$ 为两端均保留、素性相同、和为 $`v`$ 的有序对数。设 $`m`$ 为有符号步数，$`T`$ 是所有邻点的有序候选数之和。对每个有序候选，$`a,b`$ 为两端素数指示。取 $`u=\sqrt{4m+1}`$，用下列对角元的直和构成 $`Z`$，

```math
 \text{中心}\quad u(a+b-1),\qquad
 \text{邻点}\quad 2(a-b).
```

自环照计。和 [828](828-height-stepunit.md) 一样，可在第一点对固定系数列用整行 $`(1,a,b)`$，第二点不动。两个括号的平方和为一。中心非零数 $`r=\rho_d(n)`$，邻点非零数 $`T-m\bar r`$，其中 $`\bar r=\mathbb A_s\rho_d(n+s)`$。取两点距离一，二进尺度 $`\log_2 m`$。由 828 的局部和实高度公式，

```math
 \exp P_{\log_2 m,2}(Z)-T/m=r-\bar r,\qquad
 \frac{\exp(2h_\infty(Z))-4T}{4m}=r-\bar r+\frac r{4m}.
```

定义

```math
 \boxed{U_d(n)=\frac{H^2(r-\bar r)}{n(1+\kappa^2)}-\frac{M_n}n.} \qquad (1)
```

这里用 [712 第 4 节](712-height-magpiejay.md) 的实际主弧，不换成完整奇异级数。827 的换权界给 $`H^2r/n\ll h`$，所以用实读数替代只多 $`O(h/H)`$。

**纸面定理。** 有绝对常数 $`c>0`$，除至多 $`O(X\exp(-c\sqrt H))`$ 个偶数外，对整个宽度区间同时有

```math
 \boxed{U_d(n)-J(n)/n=O(h^2/\sqrt H).} \qquad (2)
```

故对任何 $`l\le\exp(c\sqrt H/2)`$，在每个含偶数的模 $`l`$ 余类内，例外比例为 $`O(\exp(-c\sqrt H/2))`$。这包括 831 的完整初积 $`W_0`$，无需删因子。未断言 $`J(n)/n`$ 在该范围内趋零。

## 2. 被替换掉的有符号量

令 $`P`$ 为奇素数对数权，$`E_d`$ 为 [741](741-height-rockpipit.md) 的双因子对数权，均截到 $`3X`$。写

```math
 B_d(v)=(E_d*E_d)(v)-\kappa^2(P*P)(v).
```

由 827 第 2 节的换权及 712 式 (2)，对全部中心有

```math
 U_d(n)-J(n)/n=
 \frac{B_d(n)-\mathbb A_s B_d(n+s)}{n(1+\kappa^2)}
 +O(h^2/H). \qquad (3)
```

这里高次素数幂和补端点只花幂次小量，截平项用 Chebyshev 界给 $`O(1/H)`$。对数换成 $`H`$ 时，短于 $`X/H^5`$ 的端段付 $`O(H^{-3})`$，其余付相对 $`O(h/H)`$ 乘两点筛与 741 给出的 $`O(h)`$。这也说明为何把 $`1+\kappa^2`$ 放在两个秩的差上。

## 3. 辅助弧内的绝对积分

令 $`Q=\lfloor\exp(\alpha\sqrt H)\rfloor`$，$`\alpha>0`$ 取足够小的绝对常数。在每个既约 $`u_0/q`$、$`q\le Q`$ 周围取半宽 $`2Q/X`$，并集记为 $`\mathcal V`$。记帽号为正指数的 Fourier 和。以下对宽度一致成立，

```math
 \boxed{\int_{\mathcal V}
 \left|\widehat E_d(\xi)^2-\kappa^2\widehat P(\xi)^2\right|\,d\xi
 \ll X h^2/\sqrt H.} \qquad (4)
```

先说明 831 的公式可用到这里的 $`Q`$。在 [Assing 讲义第 88–89 页](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf#page=88) 的素数进程估计中，前缀端点至少 $`X^{1/3}`$，先固定一个允许的模数范围 $`\exp(c_0\sqrt H)`$ 和正的误差指数。只保留推论 3 对这一整个范围允许的一个例外实特征，其他实零点贡献可并入 $`O(xe^{-c_1\sqrt H})`$。再取更小的 $`\alpha`$。若保留的导子 $`f>Q`$，则用到的模数均无此项。否则如 831 记特征和零点为 $`\chi,\beta`$，有 $`1-\beta\ll H^{-1/2}`$，且由 Siegel 界 $`f`$ 超过每个固定对数幂。

设 $`I_\nu(g)=\int_0^{3X}g(z)z^{\nu-1}e(z\theta)\,dz`$，其中 $`\theta=\xi-u_0/q`$。令 $`A_q=\mu(q)/\varphi(q)`$，$`C_{q,u_0}=[f\mid q]G_q(u_0)/\varphi(q)`$，无例外时后者为零。按 831 第 2、4 节，两和的主项分别为

```math
 \widehat E_d:\ A_q I_1(g_d)+C_{q,u_0} I_\beta(g_d),\qquad
 \widehat P:\ A_q I_1(1)-C_{q,u_0} I_\beta(1).
```

对每个乘积类代换两个因子至多损失 $`Q^2`$ 个类，恢复弧内相位再损失 $`O(Q)`$，全弧总长 $`O(Q^3/X)`$。因此先取 $`10\alpha< c_1`$ 即可让平方积分中来自前缀误差的部分为 $`O(Xe^{-c_2\sqrt H})`$。短素数前缀、素数幂和乘积平方修正的幂次节省也足够。

对 $`\nu=1,\beta`$，由 Plancherel，

```math
 \|I_\nu(1)\|_2+\|I_\nu(g_d)\|_2\ll\sqrt X,\qquad
 \|I_\nu(g_d)-\kappa I_\nu(1)\|_2\ll\sqrt X\,h/H.
```

事实上在 $`z\ge X/H^4`$ 上 $`g_d(z)=\kappa+O(h/H)`$，包括截为零的情形。其余部分对平方范数的贡献为 $`O((X/H^4)^{2\nu-1})=O(X/H^3)`$，最终 $`\nu\ge7/8`$。

对所有弧累加系数平方。由 $`|G_q|\le\sqrt f`$ 及 $`q/\varphi(q)\ll h`$，

```math
 \sum_{q,u_0}(|A_q|^2+|C_{q,u_0}|^2)
 \ll h\log(2Q),\qquad
 \sum_{q,u_0}|A_q C_{q,u_0}|\ll h\log(2Q)/\sqrt f .
```

后两种含特征的和都只取 $`q=fj`$。故在 $`\widehat E_d`$ 主项中把 $`g_d`$ 换成常数 $`\kappa`$，由平方差和 Cauchy，平方的绝对积分改变量为 $`O(Xh^2\log(2Q)/H)`$。换完后两平方只差交叉项，因为 $`(x+y)^2-(x-y)^2=4xy`$。其绝对积分至多 $`O(Xh\log(2Q)/\sqrt f)`$，若无例外则为零。由此得到 (4)。没有分别丢掉两份可能很大的特征平方。

## 4. 弧外、全部宽度和逐中心缺口

记 $`B_d^{\rm out}(v)`$ 为 (4) 内的有符号差在 $`\mathcal V^c`$ 上的第 $`v`$ 个 Fourier 系数。由 [740 第 3 节](740-height-carrioncrow.md) 和 831 第 4 节，弧外两个和均为 $`O(X Q^{-1/5})`$。这里 $`Q=X^{o(1)}`$ 且超过任意固定对数幂，足以吸收盒数和对数损失，双因子两端均大于 $`X^{1/3}`$。由 Parseval，

```math
 \sum_v |B_d^{\rm out}(v)|^2\ll X^3 H^2 Q^{-2/5}.
```

先取 $`d/H`$ 的 $`O(H^2)`$ 个网点，包括两端，网距至多 $`H^{-2}`$。对每个网点和每个所需和数，剔除弧外误差超过 $`X/H`$ 的中心。总数为 $`O(XH^7 Q^{-2/5})`$。其余中心用 (4)，得到 $`|B_d(v)|\ll X h^2/\sqrt H`$。再由 $`E_d*E_d`$ 的单调性及 $`P*P\ll Xh`$，网点间至多另付 $`O(Xh/H^2)`$。与 (3) 合并得到 (2)。

对**全部中心**，(3)、(4) 则给出另一组充分条件。固定一个宽度规则，例如 $`d=H/8`$，若最终同时有

```math
 \boxed{\begin{aligned}
 U_d(n)&\ge-1/2304,\\\frac{\Re\left(B_d^{\rm out}(n)-\mathbb A_s B_d^{\rm out}(n+s)\right)}
 {n(1+\kappa^2)}&\le1/4608 ,
 \end{aligned}} \qquad (5)
```

则吸收趋零误差后得到原命题。第二项在上述例外集外已满足，第一项需要秩下界。即使两读数相差趋零，也可能同时为负。下一步保留弧外乘积 $`(\widehat E_d-\kappa\widehat P)(\widehat E_d+\kappa\widehat P)`$ 的符号，检验能否用不同试除宽度的交叉项限制例外中心。

**核验。** 一般证明为纸面推导。Lean 辅助核验互补指示、二进与实读数、平方和、共同因子及误差传递。有限实验核了 295,454 个有序候选、4,320 组归一化读数和 3,098 个 Gauss 和的符号代数。
