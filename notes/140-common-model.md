# 140 · 不同步长给出同一条算术近似

2026-12-14 · [题面](../README.md) · [素数和](134-mod-pair.md) · [有限反射能量](139-local-root.md) · [Lean](../lean/CommonModel.lean)

假设 Dirichlet GRH。用 139 的 $`a,\eta,B=H^{12},Q=Q_n`$ 以及全部允许的步长 $`q`$。对整数上的实列取 $`\|f\|^2=n^{-1}\sum_x f(x)^2`$。限平方自由 $`d\le Q`$，写

```math
 U_{q,d}f(x)=\frac1B\sum_r\eta(r/B)c_d(r)f(x-qr),\qquad
 V_d(x)=\mathbf1_{1\le x\le n}\frac{\mu(d)c_d(x)}{\varphi(d)}.
```

对任意 $`|t_d|\le1`$ 同时有

```math
 \boxed{\displaystyle
 \left\|\sum_d t_d(U_{q,d}a-V_d)\right\|\ll_\eta H^{-3}.}\qquad (1)
```

因此 [139](139-local-root.md) 中任何两条实列 $`b_q,b_{q'}`$ 彼此相距 $`O(H^{-3})`$。更换步长甚至可以在反射两端分别进行。下文证明对每个偶数 $`|v-n|\le\sqrt n`$，

```math
 \frac1n\sum_x b_q(x)b_{q'}(v-x)
 =\frac{R_w(v)-M(v)}n+O(H^{-6}).\qquad (2)
```

## 1. 在一条剩余类上采样

令 $`Y=qB`$。对 $`l\le Q`$ 取 $`D=ql`$，$`D\le Y`$，记 $`A_D(x)=D\mathbf1_{(x,D)=1}/\varphi(D)`$。在 $`Y+1\le x\le n-Y`$ 的整数上有

```math
 \left\|\frac D Y\sum_{p\equiv x\bmod D}\log p\,
        \eta((p-x)/Y)-A_D(x)\right\|_{\rm int}^2
 \ll \frac{lH^2}B .\qquad (3)
```

下标表示仅在这段求和，分母仍为 $`n`$。先用 [134](134-mod-pair.md) 的光滑权 $`g(p/n)`$，它在所需位置为 1。对单位类 $`r\bmod D`$ 和实数 $`z`$ 令

```math
 h_r(z)=\sum_{p\equiv r\bmod D}\log p\,g(p/n)\eta((p-z)/Y)
 -\frac1{\varphi(D)}\int_0^\infty g(t/n)\eta((t-z)/Y)\,dt .
```

傅里叶变换、特征正交和 134 式 (2) 给出

```math
 \sum_r^*\int_{\mathbb R} (|h_r|^2+Y^2|h'_r|^2)\,dz
 \ll nYH^2 .
```

具体地，左端等于

```math
 \frac{Y^2}{n\varphi(D)}
 \sum_{\chi\bmod D}\int_{\mathbb R}
 (1+4\pi^2(uY/n)^2)|\widehat\eta(uY/n)|^2|E_\chi(u)|^2\,du .
```

这里 $`E_\chi`$ 取尺度 $`n`$。先在 $`|u|\le n/Y`$ 用积分界，外层按二进分段，$`|u| >n^2`$ 的部分用平凡界及任意高次衰减。

在每个 $`x\equiv r\bmod D`$ 的右侧取长度 $`D`$ 的区间。由微积分基本定理和 Cauchy，

```math
 |h_r(x)|^2\le\frac2D\int_x^{x+D}|h_r|^2
                  +2D\int_x^{x+D}|h'_r|^2 .
```

同类区间内部不交，乘 $`(D/Y)^2/n`$ 得 (3) 的单位类部分。在其余类上只可能有 $`p\mid D`$，对每个 $`x`$ 的未缩放和至多为 $`O(H)`$，故平方也满足 (3)。

## 2. 每个分母的误差

把 (3) 内的素数换成 $`a`$，在这段中只需删去 $`p\le n^{1/3}`$。这一改动的归一化范数至多 $`O(Hn^{-1/3})`$，因为所用卷积核的绝对值和一致有界。由 $`c_d(r)=\sum_{l\mid d,\,l\mid r} l\mu(d/l)`$ 和 $`(d,q)=1`$，相应主项为

```math
 \sum_{l\mid d}\mu(d/l)A_{ql}(x)
 = A_q(x)\prod_{p\mid d}(A_p(x)-1)
 = A_q(x)V_d(x).
```

故内部误差范数至多 $`O(H B^{-1/2}\sum_{l\mid d}\sqrt l)`$。而 $`|(A_q-1)V_d|^2`$ 在完整周期 $`qd`$ 上的均值为

```math
 \left(\frac q{\varphi(q)}-1\right)\frac1{\varphi(d)}.
```

这是中国剩余定理和 Ramanujan 和正交性。由于 $`qd\le n`$，延长到完整周期至多多付一倍，且 $`q/\varphi(q)-1\ll H^{-7}/\log H`$，见 139 的步长条件。

写 $`V=\sum_d V_d`$。在内部 $`U_{q,d}V=V_d+O_A(H^{-A})`$ 对任意固定 $`A`$ 成立。把每个 $`V_e`$ 展成既约频率，$`q`$ 在模 $`e`$ 下为单位，故 139 第 2 节的乘子在这些频率上为 $`\mathbf1_{d=e}+O_A(H^{-A})`$。全部频率系数绝对值和至多 $`Q`$，可提高所取的 $`A`$。

在内部之外，$`U_{q,d}`$ 只使用距端点至多 $`2Y+2`$ 的输入。由同一乘子估计，单个 $`U_{q,d}`$ 的算子范数至多 2。用 $`|V|\le Q,\ |a|\le H`$，这部分的 $`U_{q,d}(a-V)`$ 平方范数至多 $`O(Q^2Y/n)`$。

## 3. 保留不同分母的正交性

注意

```math
 \sum_{d\le Q}\left(\sum_{l\mid d}\sqrt l\right)^2
 \le Q^2\sum_{e,f\ge1}\frac1{\sqrt{ef}\,[e,f]}\ll Q^2 ,
```

其中 $`[e,f]`$ 记最小公倍数。把 $`l`$ 换成 $`d/e`$ 后按最小公倍数数项，再写 $`e=gu,f=gv,(u,v)=1`$，余和由 $`\sum_{g,u,v}g^{-2}(uv)^{-3/2}`$ 控制。合并上节各项得到

```math
 \sum_d\|U_{q,d}(a-V)\|^2\ll
 H^2Q^2/B + H^{-7}+ Q^3Y/n\ll H^{-6}.
```

当 $`d\ne e`$ 时，两个乘子的积处处为 $`O_A(H^{-A})`$，因为变量 $`q\theta`$ 不可能同时距两组中心都小于 $`1/(3Q^2)`$。于是加上 $`t_d`$ 再合并，各交叉项总和仍可任意省幂，得到 (1) 中来自 $`a-V`$ 的部分。

最后比较 $`\sum t_d U_{q,d}V`$ 与 $`\sum t_d V_d`$。内部已算得。边界上整个算子的范数至多 2，仍由乘子的分离得到，故范数误差至多 $`O(Q\sqrt{Y/n})=O(H^{-4})`$。这证明了 (1)。

## 4. 反射两端可以独立选步长

取 139 的 $`t_d=s_d`$，便有 $`\|b_q-b_{q'}\|\ll H^{-3}`$。对任意整数 $`v`$，记 $`P_v(f,g)=n^{-1}\sum_x f(x)g(v-x)`$。由对称性，

```math
 2P_v(b_q,b_{q'})=C_{b_q}(v)+C_{b_{q'}}(v)
                    -P_v(b_q-b_{q'},b_q-b_{q'}).
```

最后一项的模长至多 $`\|b_q-b_{q'}\|^2`$。前两项用 139 即得 (2)。因此任意两组步长上的凸组合用在反射两端，也保留相同的正修正与 $`O(H^{-6})`$ 误差。若只用一般的双线性扰动估计，会损失到 $`O(H^{-5/2})`$。这里关键是反射对称。

[CommonModel.lean](../lean/CommonModel.lean) 在 [009](009-marks.md) 的环境严格通过。BOC.CommonModel.offDiag 核验合并交叉项，localFactor 核验局部方差，sample、triple 核验采样和合并所需的代数，compare 核验一般双线性扰动界。仅用标准三公理。采样分析、乘子估计与 (1)、(2) 是纸面推导。

这排除了靠大幅改变两端步长来调节符号的设想。下一步检验是否能按剩余类分别选步长并保留同等精度。原题未证。
