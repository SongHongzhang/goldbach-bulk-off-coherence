# 143 · 删除负部会多扣多少

2026-12-14 · [题面](../README.md) · [逐点选择](142-point-step.md) · [主弧差](129-arc-peak.md) · [Lean](../lean/SignedWindow.lean)

取 $`n=\prod_{p\le y}p`$，记 $`H=\log n\sim y,\ h=\log H,\ Q=Q_n`$。用 142 的 $`V`$，令 $`V_+=\max(V,0),\ V_-=\max(-V,0)`$。定义

```math
 \beta=\frac12\sum_{k\ge3}\frac1{k!}
 \int_{[1,2]^k}\left(\sum_{i=1}^k(2-t_i)-2\right)_+
       \prod_{i=1}^k\frac{dt_i}{t_i}.
```

这一常数有限且严格为正。被积函数至多为 $`k`$，只取 $`k=3`$、$`1\le t_i\le 11/10`$ 就得 $`\beta\ge 7(\log(11/10))^3/120`$。以 $`P_v(f,g)=n^{-1}\sum_x f(x)g(v-x)`$ 表示反射配对，则

```math
 \begin{aligned}
 P_n(V_-,a)&=\beta h+o(h),\\[3pt]
 P_n(V_+,a)&=(3-2\log2+\beta)h+o(h),\\[3pt]
 P_{n\pm2^j}(V_\pm,a)&\ll\sqrt h\qquad(1\le j\le L_n).
 \end{aligned}\qquad (1)
```

最后一行的两个符号可独立选择。记 $`\mathcal D F=(1-\tau_n)F(n)-AF`$，其中 $`A`$ 为题面二次幂对称平均。由 [001](001-multiples-of-six.md) 和 [129](129-arc-peak.md)，

```math
 \mathcal D P_\bullet(a-V_+,a)=J(n)/n-\beta h+o(h).
```

因此把一端改成纯素数列、另一端只扣正部，得到的下界要求变严了。若改成 $`a-V=a-V_++V_-`$，右边的 $`-\beta h`$ 消失。这两个结论只比较首项。假设 Dirichlet GRH 时，142 还允许用真实逐点步长实现这两种配对，误差 $`o(1)`$。

## 1. 先计算中心

在 $`x=n-p`$ 上赋质量 $`(\log p)/n`$，这里 $`p\in P_n`$，总质量趋于 1。用 $`S(x)=\{r:y<r\le Q,\ r\mid x,\ r\text{ 为素数}\}`$，写 $`N=|S|`$。更小的素数均不整除 $`x`$。令 $`s(t)=1-\sqrt{1-T_0(t)}`$。由 129 第 1 节，对 $`X\ge1`$，

```math
 U_s(X)=\sum_d\frac{\mu^2(d)}{\varphi(d)}s(X/d)=\log X+O(1).
```

确实，$`|s(t)-T_0(t)|\ll t^{-1/2}`$ 对 $`t\ge1`$ 成立，每段 $`D<d\le2D`$ 的 $`\mu^2(d)/\varphi(d)`$ 之和有界，可用 129 的卷积或对 $`U(2D)-U(D)`$ 用单调性。分段相加即可。

在平方自由分母上展开 $`\prod_{r\mid d}(1-r\mathbf1_{r\mid x})/(r-1)`$。常数项为 $`U_s(Q)`$。标记一个 $`r\in S`$ 的项为

```math
 -\frac r{r-1}\sum_{(b,r)=1}\frac{\mu^2(b)}{\varphi(b)}
 s(Q/(rb))=-(2h-\log r)_++O(1).
```

去掉互素条件的误差为 $`O(h/r)`$。两个标记的项每项 $`O(1)`$，因为 $`Q/y^2`$ 有界。三个标记的乘积超过 $`Q`$。故

```math
 V(x)/h=2-W(x)+O((1+N^2)/h),\qquad
 W(x)=\sum_{r\in S}(2-\log r/h)_+ .\qquad (2)
```

## 2. 固定次数的矩足以求两个正部

对任意固定 $`k`$ 个互异的候选素数 $`r_1,\ldots,r_k`$，它们同时整除 $`x`$ 的质量是

```math
 \prod_{i=1}^k(r_i-1)^{-1}+O_{k,B}(H^{-B})
```

对每个固定 $`B`$ 成立。取模 $`\prod r_i\le Q^k`$ 的一个单位类用 001 的 Siegel–Walfisz 估计，取 $`B>2k+2`$ 后误差可求和。由 [Mertens 估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，在 $`t=\log r/h`$ 处放质量 $`1/(r-1)`$，所得测度弱收敛到 $`[1,2]`$ 上的 $`dt/t`$。这是对每个子区间用素数倒数和相减得到的。单点质量的最大值趋于零，故固定维乘积中排除重复点不改变极限。特别地 $`N^2`$ 的积分一致有界。

定义随机变量 $`W_*`$ 的分布。对 $`k=0,1,\ldots`$，在 $`[1,2]^k`$ 上放测度 $`\prod_i(dt_i/t_i)/(2k!)`$，取值为 $`\sum_i(2-t_i)`$。总质量为 1。将 $`W^m`$ 的指标按相同素数的位置分组，刚才的计算表明其积分趋于 $`\mathbb E W_*^m`$。具体地，若有 $`l`$ 个不同指标，极限模型中选出有序的 $`l`$ 个点并积分余点后的系数恰为 $`\sum_{k\ge l}(\log2)^{k-l}/(2(k-l)!)=1`$。

为说明正部也可取极限，先用 Taylor 公式算 $`e^{-jW}`$ 的积分，$`j`$ 为固定正整数。截在 $`m-1`$ 次时，误差的上极限不超过 $`j^m\mathbb E W_*^m/m!`$，随 $`m`$ 趋于零，因为 $`W_*\le k`$ 有全部指数矩。于是 $`e^{-W}`$ 的任意多项式都可取极限。函数 $`z\mapsto(2+\log z)_+`$ 在 0 处补零后于 $`[0,1]`$ 连续，一致多项式逼近即给出 $`(2-W)_+`$ 的结论。再用一次矩得到 $`(W-2)_+`$ 的结论。由 (2) 与正部的 Lipschitz 性，

```math
 \mathbb E(W_*-2)_+=\beta,\qquad
 2-\mathbb E W_*=2-\int_1^2(2-t)\,\frac{dt}t=3-2\log2 .
```

这证明了 (1) 前两式。

## 3. 移位端只用二阶矩

令 $`v=n\pm2^j`$。在 $`x=v-p`$ 处展开 $`V(x)^2`$，每对分母的最小公倍数至多 $`Q^2`$。照第 2 节处理单位类，端点至多损失 $`O(Q^2 H/\sqrt n)`$，误差可任意省对数幂。于是可令各素数处的 $`p`$ 独立均匀地取非零剩余类。令 $`Z_r=(1-r\mathbf1_{r\mid x})/(r-1)`$。逐对取期望后再取绝对值、放开分母限制，得到

```math
 P_v(V^2,a)\le\prod_{r\le Q}
 (1+2|\mathbb E Z_r|+\mathbb E Z_r^2)+o(1).
```

当 $`r\nmid v`$ 时，两个矩依次为 $`-1/(r-1)^2`$ 和 $`1/(r-1)+(r-2)/(r-1)^3`$。当 $`r\mid v`$ 时，$`Z_r=1/(r-1)`$。后一类除 2 外均大于 $`y`$，其倒数和为 $`O(H/(y\log y))`$。故乘积 $`\ll\log Q\ll h`$。由 Cauchy 得 (1) 最后一式。

[SignedWindow.lean](../lean/SignedWindow.lean) 在 [009](009-marks.md) 的环境严格通过。BOC.SignedWindow.expand、oneAtom 核验乘积展开和两局部矩，tail、triple 检查负部起始阶及三点下界，clip、debit 核验截断误差和扣除方向。仅用标准三公理。矩极限与 (1) 为纸面推导，未证明原题。
