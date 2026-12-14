# 141 · 按剩余类选择不同的步长

2026-12-14 · [题面](../README.md) · [有限反射](139-local-root.md) · [整列比较](140-common-model.md) · [Lean](../lean/ClassStep.lean)

假设 Dirichlet GRH。用 139、140 的记号。选整数 $`1\le m\le H=\log n`$，对每个 $`j\bmod m`$ 任取 139 允许的步长 $`q_j`$。记 $`U_q=\sum_{d\le Q}\mu^2(d)s_dU_{q,d}`$，令

```math
 b(x)=a(x)-(U_{q_j}a)(x)\quad(x\equiv j\bmod m).
```

另一端 $`b'`$ 可以另选模数及步长。对任意整数 $`v`$，写 $`P_v(f,g)=n^{-1}\sum_x f(x)g(v-x)`$。则对所有偶数 $`|v-n|\le\sqrt n`$ 一致有

```math
 P_v(b,b')=\frac{R_w(v)-M(v)}n+O(H^{-9/2}).\qquad (1)
```

特别地，139 的正修正比这里的误差大。用同一对实列定义 $`F=(1-\tau)P_n(b,b')-A(P_\bullet(b,b'))`$，要推出原题，仍只需为每个充分大的偶数找到一对满足 $`F\ge-1/1152`$ 的选择。

## 1. 为什么要再算一次配对

令 $`V=\sum_{d\le Q}\mu^2(d)s_d V_d`$，并记 $`z=U_{q_j}a-V`$ 在第 $`j`$ 个类上的取值，拼成整数上的一条列。由 140 式 (1)，

```math
 \|z\|^2\ll mH^{-6},\qquad
 |P_v(z,z')|\ll H^{-5}.
```

但单边只用 Cauchy 会得到 $`|P_v(z,a)|\ll H^{-2}`$，盖住 $`H^{-4}`$ 量级的正修正。下面在每一个类上分别计算。以 $`I_j`$ 表示该类的指示函数，先固定该类所用的 $`q`$。

## 2. 细分后只在一端选类

取 $`l\le Q,\ D=ql,\ N=[D,m],\ Y=qB`$，方括号表示最小公倍数。用 140 的单位类函数 $`A_k(x)=k\mathbf1_{(k,x)=1}/\varphi(k)`$。对全部素数的有序对定义

```math
 W=\frac1n\sum_{p,p'}(\log p)(\log p')\,
  \eta((p+p'-v)/Y)
  \mathbf1_{p+p'\equiv v\bmod D} I_j(v-p').
```

有一致估计

```math
 W=\frac B l\ \mathbb E_{x\bmod N}
       I_j(x)A_D(x)A_N(v-x)+O(\sqrt m\, H^2).\qquad (2)
```

使用 [134 第 1 至 3 节](134-mod-pair.md) 的素数和，这次在模 $`N`$ 的单位类上做，$`N\le Dm\le n`$。删去 $`p`$ 或 $`p'`$ 整除 $`N`$ 的项损失 $`O((B/l+1)H^2/n)`$，因为固定一端后另一端在窗中至多 $`O(B/l+1)`$ 个整数。用 $`\lambda=Y/n,\ f(t)=\eta((t-v/n)/\lambda)`$，反演因子为 $`\widehat f(u)/n`$，有 $`|\widehat f(u)|\ll_k\lambda(1+\lambda|u|)^{-k}`$。

细类配对矩阵的行列指标记为 $`i,r`$，两者均为单位。非零元满足

```math
 i+r\equiv v\bmod D,\qquad r\equiv v-j\bmod m.
```

固定 $`i`$ 至多有一列，固定 $`r`$ 至多有 $`N/D\le m`$ 行。先在非空行上 Cauchy，再数每列被用了几次，得算子范数至多 $`\sqrt m`$。于是 134 式 (2)、(3) 在每个二进频段上给双误差原来的界乘 $`\sqrt m`$，合计 $`O(\sqrt m\,H^2)`$。

核对线性项。令 $`g_0=(D,m)`$。可用行的条件为 $`i\equiv j\bmod g_0,\ (v-i,D)=1,\ (v-j,m)=1`$。可用列的条件为 $`r\equiv v-j\bmod m,\ (v-r,D)=1`$，每个这样的列有 $`\varphi(N)/\varphi(D)\le m`$ 行。由容斥和特征正交，这些权的特征系数绝对值和均至多 $`m2^{\omega(D)}`$。确实，每个容斥项与原同余条件合并后为空或一个余类，在单位群上该类的系数绝对值和至多 1。故 134 的线性项总计

```math
 \ll \frac{\lambda\sqrt n}{\varphi(N)} n^{o(1)}
 \le (B/l)n^{-1/2+o(1)} .
```

两端主项相乘，每个可用列给上述数目的行。由 $`g*g(t)=t`$ 在支撑内成立，积分给出 $`\lambda v/n`$，这里用 $`\eta`$ 偶且积分为 1。乘上 $`n/\varphi(N)^2`$ 和行列对数，正是 (2) 主项乘 $`v/n`$。换成 1 的损失可忽略，因 $`B=H^{12}`$，两个单位类因子至多为 $`O(\log H)`$。

## 3. 去掉步长依赖

因 $`(q,lm)=1`$，令 $`k=[l,m]`$，(2) 的期望由中国剩余定理化为

```math
 \mathfrak S_q(v)\,\mathbb E_{x\bmod k} I_j(x) A_l(x) A_k(v-x).
```

用 [138](138-short-project.md) 的 $`c_d(r)`$ 整除展开，把 (2) 乘 $`l\mu(d/l)/B`$，再按 $`l\mid d`$ 和 $`d`$ 求和。总误差为 $`O(\sqrt m\,H^2 Q^2/B)`$。先在每个 $`d`$ 内把各项的期望都提升至模 $`[d,m]`$。这不改均值，因为更大模数的单位均匀投到小模数的单位。随后 $`\sum_{l\mid d}\mu(d/l)A_l(x)=\mu(d)c_d(x)/\varphi(d)`$。于是

```math
 P_v(I_j U_q a,a)=\mathfrak S_q(v)P_v(I_j V,a)
                        +O(\sqrt m\,H^{-6}).\qquad (3)
```

在右端，把完整周期换成实际素数平均用 [001](001-multiples-of-six.md) 的小模数 Siegel–Walfisz 估计，模数至多 $`Qm\ll H^3`$，取任意足够高的对数精度。左端把全部素数换回题面范围时，每个和数最多删 $`O(Y+\sqrt n)`$ 对，$`Y/n\le H^{-12}`$，即使用 $`\sum_r|u_r|\ll Q^2`$ 也只花 $`O(H^{-6})`$。右端的区间端点差只有 $`O(\sqrt n)`$ 项。

现在对所有类求和。由 139 所用的 $`|\mathfrak S_q(v)-1|\ll H^{-7}/\log H`$，以及

```math
 \sum_j|P_v(I_j V,a)|\le Q\,\frac1n\sum_x a(x)\ll Q,
```

得到 $`|P_v(z,a)|\ll m^{3/2}H^{-6}+H^{-5}\ll H^{-9/2}`$。

## 4. 另一端为算术列

还须估计 $`P_v(z,V)`$。固定 $`j`$ 和右端的 $`V_e`$，先把 $`I_j(x)V_e(v-x)`$ 在区间内的公式延伸成周期 $`k=[m,e]`$ 的函数。将左端 $`U_q a`$ 展开，令 $`y=x-qr`$。在 $`1\le y\le n`$ 上，每个 $`r`$ 至多多计 $`O(Y+\sqrt n)`$ 个端点。为使误差足够小，使用

```math
 \sum_r |u_r|\ll Q .
```

由 Cauchy，只需对 $`\sum_{d\le Q}\mu^2(d)s_dc_d(r)`$ 在权 $`\eta(r/B)/B`$ 下取平方平均。展开成既约相位后对角至多 $`Q^2`$，非对角由间距 $`Q^{-2}`$ 和 Poisson 求和任意省幂。因此在单个 $`j`$ 上合计所有右端 $`e`$ 后，端点损失为 $`O(Q^2H(Y+\sqrt n)/n)=O(H^{-7})`$。

再按模 $`k`$ 将 $`a(y)`$ 换成 $`A_k(y)`$ 的完整周期平均，任意对数精度仍可用。变回 $`x`$，要算的是 $`U_q A_k(x)`$。周期函数 $`A_k`$ 的有限展开为

```math
 A_k(x)=\sum_{d\mid k}\mu(d)c_d(x)/\varphi(d).
```

因 $`(k,q)=1`$，139 的乘子在分母 $`d\mid k`$ 上以任意对数精度给出 $`s_d`$ 或零，按 $`d\le Q`$ 或 $`d>Q`$ 区分。此处不同频率相距至少 $`1/(kQ)`$，仍足够。对右端周期函数求平均时，$`V`$ 中分母不整除 $`k`$ 的频率恰好消失。把完整周期换回区间，逐项只需处理至多 $`kQ`$ 长的余段。因此 $`P_v(I_j U_q a,V)=P_v(I_j V,V)+O(H^{-7})`$。合计得 $`|P_v(z,V)|\ll H^{-6}`$。

将 $`b=a-V-z`$ 和 $`b'=a-V-z'`$ 代入，以上界说明 $`P_v(b,b')`$ 与 $`P_v(a-V,a-V)`$ 相差 $`O(H^{-9/2})`$。取两个步长恒为 1 再用 139 得 (1)。由于 (1) 一致，允许看过素数后选择每个余类的步长。但这种选择仍不足以让反射量发生常数量级的变化。

[ClassStep.lean](../lean/ClassStep.lean) 依 [009](009-marks.md) 严格核验。BOC.ClassStep.fibers、matrix 核验列重数与复数配对估计，patch、expand、transfer 核验按类组合、双线性展开和预算传递。仅用标准三公理。分析部分及 (1) 属纸面推导。原题未证，下一步要区分小周期选择和直接依赖局部素数的选择。
