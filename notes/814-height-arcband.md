# 814 · 真素数表的短分母频带有统一下界

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightArcBand.lean)

[813](813-height-arcmix.md) 用三分之一附近的频率改变子表。现在回到**完全未删的真表**。这些频率对原读数的贡献很小。把有理数分母放大到对数的任意固定次幂，整个频带仍有单向下界。

## 1. 可从待证部分移走哪些频率

沿用 [803](803-height-stepedge.md)、[811](811-height-oddwave.md) 的 $`a,D,H,K,Y,W,w,L`$ 和实读数 $`\mathcal A(a)`$。记 $`e(t)=\exp(2\pi it)`$，用模一距离。固定 $`A>2`$，令

```math
 X=H^A,\qquad R=\exp(c_A\sqrt H),\qquad
 \mathcal U=\bigcup_{d\le X}\ \bigcup_{(b,d)=1}
 \{t:\|t-b/d\|_{\mathbb R/\mathbb Z}\le R/n\}.
```

其中 $`c_A>0`$ 充分小，$`b`$ 取模 $`d`$ 的代表。也可把 $`R`$ 换成任意 $`H^B`$，$`B>0`$ 固定。对每个窗口分母 $`q`$，在 $`V_q(a)`$ 中只保留 $`k/q\in\mathcal U`$ 的本原频率，得到读数 $`\mathcal A_{\mathcal U}`$。步差和反射分别保持这部分与其正交补。对所有充分大的偶数一致有

```math
 \boxed{\mathcal A_{\mathcal U}\ge-o(1),\qquad
 \frac{J(n)}n\ge 2\mathcal A_{\mathcal U^c}-o(1).} \qquad (1)
```

所以只要证明 $`\mathcal A_{\mathcal U^c}\ge-1/4608`$ 就够了。这个分解在实内积中进行，尚未把单独的频率投影当作整映射。

## 2. 从大分母转到短分母

记 $`s_i=2^i`$，$`\widehat a(t)=(H/n)\sum_x a_x e(-tx)`$。由 [811 式 (1)](811-height-oddwave.md) 和 Parseval，

```math
 \mathcal A_{\mathcal U}=\frac{C_n}w\sum_q\frac qY
 \sum_{\substack{k\bmod q,\ (k,q)=1\\k/q\in\mathcal U}}
 M(k/q)\,\Re\left(e(nk/q)\widehat a(k/q)^2\right),
 \qquad C_n=\frac{Lwn^2Y}{HD}\asymp H^2,
```
```math
 M(t)=\frac1L\sum_{i< L}
 \left(1+\cos(4\pi s_i t)-2\cos(2\pi s_i t)\right).
```

步从一开始。居中差的乘子平方为 $`-2(1-\cos(2\pi s_i t))`$，再乘邻点平均的余弦，故得到上式的符号。

各弧互不相交。对 $`k/q=b/d+h/(dq)`$ 选取靠近 $`b/d`$ 的提升，$`h=dk-bq\ne0`$，因为 $`q>X`$ 且频率本原。设 $`z=nh/(dq)`$。按 [809 第 2 节](809-height-primefold.md) 的 [Siegel–Walfisz 定理](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11)（取指数 $`A+1`$，模一用模二的奇数类），按模 $`d`$ 的单位类分部求和得到

```math
 \widehat a(k/q)=105\,\frac{\mu(d)}{\varphi(d)}I_n(z)
 +O_A\big(H^{O_A(1)}(1+R)e^{-\eta_A\sqrt H}\big),\quad
 I_n(z)=\int_{1/\sqrt n}^1\frac H{\log(nu)}e(-zu)\,du .
```

小端和三个标记已并入误差。每个 $`q`$ 至多涉及 $`H^{O_A(1)}(1+R)`$ 项。令 $`c_A<\eta_A/5`$ 即可忽略总误差，也可将 $`M(k/q)`$ 换成 $`M(b/d)`$，因误差 $`O(R/\sqrt n)`$。

固定 $`b,d,h`$。暂只计整除性，$`q`$ 必在模 $`d`$ 的一个余类。记 $`t=K/d`$。由单调分部积分，$`|I_n(z)|\ll\min(1,1/|z|)`$，而 $`|z|\asymp t|h|`$。于是对 $`d\le D_0\le X`$ 的部分，逐项取绝对值后总计至多

```math
 \ll C_n\sum_{d\le D_0}\frac1{d\varphi(d)}
 \sum_{h\ne0}\frac1{t^2h^2}+o(1)
 \ll D_0/H^2+o(1).
```

这里 $`w\gg X`$，且 $`\sum_{d\le D_0}d/\varphi(d)\ll D_0`$，可按 [809](809-height-primefold.md) 的除数展开。故 $`D_0=o(H^2)`$ 的部分可直接略去。这包括 813 第 3 节的频率，取 $`R`$ 为指数宽度或足够大的对数幂即可。

## 3. 本原条件与慢相位

写 $`\mathrm{sinc}(z)=\sin(\pi z)/(\pi z)`$，在零处取一。将 $`e(z)I_n(z)^2`$ 换成 $`\mathrm{sinc}^2(th)`$，$`q/Y`$ 换成一。单项误差在系数之外为

```math
 \ll \min(1,1/|th|)\min(1/H,1/|th|).
```

确实，$`I_n(z)`$ 与 $`e(-z/2)\mathrm{sinc}(z)`$ 之差为 $`O(1/H)`$，由积分权的绝对差和 $`\int_0^1|\log u|\,du=1`$ 得出。将 $`z`$ 换成 $`th`$ 用 $`|z\,\mathrm{sinc}'(z)|\ll1`$ 和 $`q/Y=1+O(H^{-2})`$。大参数时直接用衰减界。上述误差对 $`h\ne0`$ 求和再乘 $`t`$ 至多 $`O((\log H)/H)`$，由单调积分比较即得。取消截断只需补 $`|th|>R`$ 的尾，乘 $`t`$ 后为 $`O(1/R)`$。按上一节的余类计数，合计误差至多

```math
 \ll (C_n/K)\left(\frac{\log H}H+\frac1R\right)
 \sum_{d\le X}\frac1{\varphi(d)}=o(1).
```

本原条件给出一个与 $`b`$ 无关的精确密度。若 $`g\mid k,q`$ 则 $`g\mid h`$，且换成 $`q=gq'`$ 后恰要 $`bq'\equiv-h/g\bmod d`$。反演得窗口计数

```math
 \sum_{g\mid |h|}\mu(g)\left(\frac w{gd}+O(1)\right)
 =\frac wd\frac{\varphi(|h|)}{|h|}+O(\tau(|h|)).
```

取整误差只在原有效范围 $`|th|\le 2R`$ 内使用，总量除以 $`w`$ 后趋零，然后才延长密度主项。至此可完整地对 $`b`$ 求和。
## 4. 二幂移位在这个频带消失

沿用 [752](752-height-longpipit.md) 的 $`a_v(d)=\mu^2(d)c_d(v)/\varphi(d)^2`$，其中 $`c_d`$ 为 Ramanujan 和。记

```math
 F(t)=t\sum_{h\ne0}\frac{\varphi(|h|)}{|h|}\mathrm{sinc}^2(th),\quad
 S(v)=\sum_{d\le X}a_v(d)F(K/d),\quad
 S_i=\frac{S(n+s_i)+S(n-s_i)}2.
```

对每个 $`b/d`$ 展开步乘子再求和，余弦给相应的两个移位，故

```math
 \mathcal A_{\mathcal U}=
 \frac{105^2 C_n}{K}\frac1L\sum_{i=1}^{L-1}
 \left(S(n)+S_{i+1}-2S_i\right)+o(1). \qquad (2)
```

有 $`0\le F(t)\ll\min(1,1/t)`$，且 $`0< t\le1`$ 时

```math
 F(t)=1/\zeta(2)+O(t\log(2/t)).
```

事实上 $`\sum_{h\le u}\varphi(h)/h=u/\zeta(2)+O(\log(2u))`$，展开 $`\sum_{r\mid h}\mu(r)/r`$ 即得。对 $`\mathrm{sinc}^2`$ 分部求和，其导数绝对值乘 $`\log(2+|x|)`$ 后可积，全实线的积分 $`\int\mathrm{sinc}^2=1`$ 由单位区间的 Parseval 得到。$`F`$ 在正半轴连续。

现在 $`L^{-1}\sum_{i=1}^L |S_i|=o(1)`$。为见这一点，按 [785](785-height-cosetgap.md) 的最大素因子办法，固定 $`P`$，仅含 $`p\le P`$ 的平方自由分母只有有限个，对应 $`F(K/d)\to0`$。对最大素因子 $`p>P`$，其余因子的绝对和至多 $`\prod_{\ell< p}(1+1/(\ell-1))\ll\log p`$，乘积取素数。若 $`p\nmid n\pm2^i`$，本因子为 $`-1/(p-1)^2`$，否则为 $`1/(p-1)`$。每种符号下满足整除的比例至多 $`1/o_p+1/L`$，其中 $`o_p`$ 是二模 $`p`$ 的乘法阶。平均尾至多常数倍的

```math
 \sum_{P< p\le X}\log p
 \left(\frac1{p^2}+\frac1{p\,o_p}+\frac1{pL}\right).
```

由 [733 第 3 节](733-height-jackdaw.md) 前两项收敛，末项为 $`O((\log X)^2/L)`$。先令 $`n`$ 再令 $`P`$ 趋于无穷即可。另有 $`S(n)=O(\log X)`$，故 (2) 只剩 $`105^2 C_n S(n)/K+o(1)`$。

## 5. 中心可保留正质量

不能由 $`F\ge0`$ 直接判号，因为 $`a_n(d)`$ 有负项。用 752 第 4 节的 Dirichlet 卷积

```math
 d a_n(d)=(w_n*h_n)(d),\quad
 w_n(m)=[\mathrm{rad}(m)\mid n],\quad
 A_n(y)=\frac1y\sum_{m\le y}w_n(m).
```

这里 $`w_n`$ 与窗口分母数 $`w`$ 不同。由该节局部公式，$`\sum |h_n(u)|\log(2u)/u`$ 有统一可和上界，因素数处及平方处除以相应幂后都为 $`O(1/p^2)`$。又

```math
 L_n=\sum_u h_n(u)/u=\prod_{p\nmid n}(1-1/(p-1)^2)\ge 3/5.
```

最后一个界用 $`n`$ 为偶数，乘积再补入全部正偶数作 $`p-1`$ 得 $`2/\pi`$，也可仅用 $`\prod(1-x_i)\ge1-\sum x_i`$ 分离首因子估计余项。令

```math
 G_u=\sum_{m\le X/u}\frac{w_n(m)}m F(K/(um)),\qquad G=G_1.
```

则

```math
 |S(n)-L_nG|\le C\left(A_n(K)+A_n(X)\right)+o(1). \qquad (3)
```

确实，逐个固定 $`u`$ 比较 $`G_u,G`$。少掉的上段 $`X/u< m\le X`$ 代价 $`\ll A_n(X)\log u+o_u(1)`$，由 752 的一致密度引理和分部求和。其余差的绝对值至多把下式的和取遍全部正整数，

```math
 \sum_m\frac{w_n(m)}m |F(K/(um))-F(K/m)|
 = A_n(K)\int_0^\infty|F(t/u)-F(t)|\,\frac{dt}t+o_u(1).
```

右端仍由同一密度引理，先取固定紧区间作阶梯逼近。两尾由第 4 节的衰减及零点附近展开控制。积分按 $`(0,1),(1,u),(u,\infty)`$ 拆开为 $`O(\log(2u))`$。未取极限时，直接用 $`w_n\le1`$ 和相同三段上的几何分段，也给 $`|G_u-G|\ll\log(2u)`$，对所有 $`u`$ 一致。故以 $`|h_n(u)|/u`$ 求和，先截尾再放开，得 (3)。

选固定 $`b_0`$ 充分大，使 $`0< t\le 1/b_0`$ 时 $`F(t)`$ 有绝对正常数下界 $`c_0`$。对任意固定 $`T>1`$，当 $`n`$ 充分大时 $`[b_0K,b_0TK]`$ 和 $`[X/T,X]`$ 不交，因为 $`X/K\to\infty`$。只取这两段即得

```math
 G\ge c_0\log T\left(A_n(K)+A_n(X)\right)+o_T(1).
```

固定 $`T`$ 使 $`c_0\log T>2C`$，代入 (3) 得 $`S(n)\ge G/10-o(1)`$。结合 (2) 及 [803 式 (3)](803-height-stepedge.md) 得 (1)。这里不要求中心贡献趋零。

**核验与边界。** 一般结论为纸面证明。Lean 辅助核验整除、相位、倍角、端点、误差吸收及常数传递。小模数实验核 14,220 个完整周期内的本原计数、21,060 个反射乘子求和及 3,861 组算术权和三角核恒等式。下一步用一张共同输入表扣除这些频带，检验能否仍以两点相同的整数投影读出剩余方向。
