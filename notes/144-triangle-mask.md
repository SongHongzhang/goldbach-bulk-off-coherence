# 144 · 最小高度的对称非负修正

2026-12-14 · [题面](../README.md) · [正修正](139-local-root.md) · [截去负部的损失](143-signed-window.md) · [Lean](../lean/TriangleMask.lean)

假设 Dirichlet GRH。令 $`H=\log n,\ h=\log H,\ Q=Q_n,\ L=L_n,\ \tau=\tau_n`$。对整数上的有限实列定义

```math
 P_v(f,g)=\frac1n\sum_x f(x)g(v-x),\qquad
 B(f,g)=(1-\tau)P_n(f,g)-A P_\bullet(f,g).
```

这里 $`A`$ 是 [001](001-multiples-of-six.md) 的二次幂对称平均。记 $`a`$ 为题面素数对数权。存在显式的非负列 $`F`$，仅取零和一个正值，支撑于 $`[1,n]`$，使得

```math
 \frac{J(n)}n=B(a-F,a-F)+
 \tau(2-T_0(Q)-T_0(Q/2))+O(H^{-6}).\qquad (1)
```

令 $`C=3-2\log 2`$。对所有充分大的偶数可取 $`\|F\|_\infty\le\sqrt{3Ch}+O(1)`$。若要求 $`F`$ 在偶数上为零，可取 $`\sqrt{6Ch}+O(1)`$。两者沿素数连乘积均达到最优首项，允许任意非负实值也无法降低首项。

式 (1) 只匹配整个带符号的差。正修正有 $`H^{-4}`$ 量级，因此若能证明 $`B(a-F,a-F)\ge-1/1152`$，就能保留题面常数。尽管 $`F`$ 很简单，这个不等式仍未证明。

## 1. 将目标写成一个实数

令

```math
 T(v)=\sum_{d\le Q}\frac{\mu^2(d)c_d(v)}{\varphi(d)^2}T_0(Q/d),
 \qquad D=(1-\tau)T(n)-AT.
```

由 [139 第 1 节](139-local-root.md) 和 001 的主弧展开，

```math
 J(n)/n=B(a,a)-D+\tau(2-T_0(Q)-T_0(Q/2))+O(H^{-6}).
```

这里 $`T_0`$ 和主弧宽度完全沿用 139。由 [004](004-truncation.md) 的一致移位估计、001 的中心非负展开和 [129](129-arc-peak.md) 的锐上界，

```math
 -O(1)\le D\le Ch+O(1),
 \qquad D=Ch+O(1)\quad\left(n=\prod_{p\le y}p\right).
```

因此只需用 $`F=cg`$ 实现 $`2cB(a,g)-c^2B(g,g)=D+O(H^{-6})`$。写 $`\delta=1`$ 或 $`1/2`$，分别对应允许全部整数或只用奇数。以下所有 $`g`$ 在允许范围外取零。

## 2. 左右两半涂相反的颜色

先设 $`D>0`$。令 $`t=n/2`$。在 $`1\le x<t`$ 取 $`g(x)=\mathbf1_{x\equiv t\bmod3}`$，在 $`t<x\le n`$ 取 $`g(x)=1-\mathbf1_{x\equiv t\bmod3}`$，令 $`g(t)=0`$。只用奇数时，再把所有偶数位置清零。则

```math
 P_n(g,g)=0,\qquad
 P_{n\pm2^j}(g,g)=\delta/3+O(n^{-1/2}).
```

确实，除去距中点和端点 $`O(\sqrt n)`$ 的项，配对的两端分处两半。左半的指定类反射到右半时，由于 $`3\nmid 2^j`$，必在右半的取值 1 处。每对都可反向计入。奇数限制恰好使主项减半。

对 $`v=n,n\pm2^j`$ 均有 $`P_v(a,g)=1/2+O(H^{-10})`$。用模 3 的素数定理分别计算两半，素数在两个单位类中各占一半，对任一固定的素数余类，左右两个指标恰好互补。边界和立方截断损失至多 $`O(H/\sqrt n)`$。另因素数全奇且 $`v`$ 偶，清零偶数位置不影响线性项。因此取正根

```math
 (\delta/3)c^2-\tau c=D
```

就有 (1)，且 $`c=\sqrt{3D/\delta}+O(\tau)`$。

## 3. 两半同色处理另一个方向

若 $`D=0`$，取 $`F=0`$。若 $`D<0`$，在整个允许范围内令 $`g(x)=\mathbf1_{x\equiv t\bmod3}`$。这时中心配对为 $`\delta/3+O(1/n)`$，每个移位配对为零。令 $`b(v)=\tfrac12\mathbf1_{3\nmid v-t}`$，则 $`P_v(a,g)=b(v)+O(H^{-10})`$。取

```math
 k=(1-\tau)\delta/3,\quad u=(1-\tau)b(n)-Ab,\qquad
 c=(u+\sqrt{u^2-kD})/k.
```

于是 $`kc^2-2uc=-D`$，且 $`c=O(1)`$。这也给出 (1)。

## 4. 为什么高度不能再省一个固定比例

下面 $`g`$ 可以是允许范围内的任意 $`[0,1]`$ 值列。写 $`d_j(x)=g(x)-g(x-2^j)`$，$`E_j=n^{-1}\sum_x d_j(x)^2`$，定义到 $`j=L+1`$。反射恒等式为

```math
 B(g,g)=-\frac1{2Ln}\sum_{j=1}^L\sum_x
 d_j(x)d_j(n+2^j-x)-\tau P_n(g,g).
```

展开可见每个内和除以 $`n`$ 后为 $`P_{n+2^j}+P_{n-2^j}-2P_n`$。由 Cauchy，绝对值至多 $`E_j`$。对任意 $`u,v,w\in[0,1]`$，

```math
 (u-v)^2+(v-w)^2+(w-u)^2\le2 .
```

将平方项 $`u^2,v^2,w^2`$ 分别换成 $`u,v,w`$，右边减去所得上界恰为 $`2uvw+2(1-u)(1-v)(1-w)`$。取 $`x,x+2^j,x+2^{j+1}`$ 上的函数值，至多 $`\delta n+O(\sqrt n)`$ 个起点有贡献。故

```math
 2E_j+E_{j+1}\le2\delta+O(n^{-1/2}),\qquad
 |B(g,g)|\le\delta/3+O(1/L).
```

第二式用相邻项求和后仅剩一个首尾差，并计入 $`\tau`$。设任意非负修正的高度为 $`M`$，将它除以 $`M>0`$ 后应用上式。若 (1) 成立，由 $`|B(a,g)|\ll1`$ 必有

```math
 D\le(\delta/3+O(1/L))M^2+O(M)+O(H^{-6}).
```

沿素数连乘积，解此二次不等式即得 $`M\ge\sqrt{3Ch/\delta}-O(1)`$。高度为零时显然不能匹配该序列的主项。

[TriangleMask.lean](../lean/TriangleMask.lean) 按 [009](009-marks.md) 的环境严格通过。BOC.TriangleMask.triangle、chain、reflect 核验三点不等式、相邻求和及有限反射界，solve、unitColor、flip 核验二次方程、二幂模 3 非零与反色差。仅用标准三公理。素数分布、渐近最优性及 (1) 是纸面推导。下一步研究哪些位置仍可自由赋值，以及这些位置怎样影响线性项。
