# 161 · 只用指定奇偶性的一个平方

2026-12-14 · [题面](../README.md) · [Lean](../lean/RatioMask.lean)

沿用 [159](159-soft-cut.md) 的 $`H=\log n,\ h=\log H,\ v=n,n\pm2^j`$。任取 $`\sigma=\pm1`$。只给定一种奇偶性时，正交公式会额外产生差为零的一层，其系数可达 $`v`$。下面的权使这一层在换窗前后都严格为零。配对公式无需 GRH。

## 1. 分数上的两个权值

取 $`r=\mathrm{rad}(v),\ D_0=vr`$，素数 $`3v< P<6v`$，$`N=D_0P`$。在 $`\mathbb F_P^\times`$ 上定义实函数 $`W`$，仅在如下点取非零值。

```math
 t_j=1-v/j,\quad 1\le j< v,\qquad
 W(t_j)=\begin{cases}1&j\ \text{odd},\\-v/(v-2)&j\ \text{even}.\end{cases}
```

这些点互异，不含 1，且 $`t_j^{-1}=t_{v-j}`$。下标中有 $`v/2`$ 个奇数和 $`v/2-1`$ 个偶数，故 $`W`$ 的和为零。对模 $`P`$ 的特征作展开

```math
 c_\psi=\frac1{P-1}\sum_t W(t)\overline{\psi(t)},\qquad
 W(t)=\sum_{\psi\ne1}c_\psi\psi(t).
```

每个 $`c_\psi`$ 是实数，绝对值至多 $`v/(P-1)`$，主特征系数为零。将 $`W`$ 在零点补零。取模 $`D_0`$ 的本原特征 $`\xi`$，则 $`\chi=\xi\psi`$ 在 $`\psi\ne1`$ 时的导子恰为 $`N`$。

## 2. 两种正交条件

写 $`S_\chi(f)=v^{-1/2}\sum_{l\ge1}\Lambda(l)\chi(l) f(l/v)`$。考虑

```math
 \frac{2\sigma\mu(r)}{\varphi(v)}
 \sum_{\substack{\xi\bmod D_0\ \mathrm{primitive},\ \psi\bmod P\\[2pt]
 \psi\ne1,\ \xi(-1)\psi(-1)=\sigma}}
 c_\psi |S_{\xi\psi}(f)|^2 .\qquad (1)
```

对 $`(lm,N)=1`$，展开奇偶条件的指示函数，先对 $`\xi`$ 用 159 第 1 节，后对 $`\psi`$ 求和。除去 $`\Lambda(l)\Lambda(m)f(l/v)f(m/v)/v`$ 后，系数为

```math
 \mathbf1_{v\mid l+m} b_{(l+m)/v} W(-l/m)
 +\sigma\mathbf1_{v\mid l-m} b_{|l-m|/v} W(l/m).
```

不满足整除条件的项直接置零。这里 $`b_k=\prod_{p\mid(r,k)}(1-p)`$。对 $`k\ge1`$ 有 $`|b_k|\le k`$，$`b_1=1`$。当 $`l=m`$ 时 $`W(1)=0`$，不必估计 $`b_0`$。非单位的系数始终为零。

先设 $`f`$ 支撑在 $`(0,3/2)`$。若某个比值为 $`t_j`$，把它写成 $`1-kv/m`$ 就得到 $`m\equiv kj\bmod P`$。

* 和为 $`kv`$ 时 $`k=1,2`$。由范围得 $`m=kj`$，而 $`m`$ 与偶数 $`v`$ 互素。因此只有 $`k=1`$，且权为 1。
* 差满足 $`m-l=kv`$ 且非零时 $`k=\pm1`$。正号要求 $`m=j< v`$，负号要求 $`P\mid m+j`$，两者均不可能。

## 3. 换窗后的无穷差层

取 [157](157-skew-pair.md) 的 $`p`$，原窗为 $`w(x)=p(4x/9)`$。在 $`x\le1`$ 它恒为 1，在 $`x\ge153/128`$ 它恒为 0。取 [158](158-rad-lift.md) 的 $`\mathcal D,D(s), A=v^{1/100}`$。用 $`f=\mathcal D w`$ 时仅在 $`x\le2/A`$ 有变化，窗仍一致有界。因此 (1) 为 $`R_w(v)/n+O(H^2/A+H^3/\sqrt n)`$。这里 $`R_w`$ 仍指题面的素数权配对。误差还计入高次素数幂、两端截断、非单位和分母的替换，见 [156](156-three-heat.md)。

再把 $`w`$ 换成 159 的 $`w_*`$，在 Mellin 侧乘上该篇的 $`M(s)`$。单次固定伸缩只改常数。写 $`g(x)=(1+x)^{-10}`$。两窗施加 $`\mathcal D`$ 后均为 $`O(g(x))`$，差为 $`O(H^{-80}g(x))`$。和层沿用 159。差层 $`m=l+kv,\ k\ge1`$ 已有无穷多对，但有

```math
 \frac1v\sum_{l\ge1}\log(2l)\log(2l+2kv)g(l/v)g(l/v+k)
 \ll (H+\log(2k))^2 k^{-10}.
```

按 $`l/v`$ 的整数部分分组即得，因为每组至多 $`v`$ 个点。反向同理。再乘 $`O(k H^{-80})`$ 求和，总损失 $`O(H^{-78})`$。

令 $`\widehat w(s)=\int_0^\infty w(x)x^{s-1}\,dx`$，取每条 $`\chi`$ 的非平凡零点，按重数计。令

```math
 U_\chi=\sum_{|\Im\rho|\le Ch}
 v^{\rho-1/2}\widehat w(\rho)D(\rho)M(\rho).
```

由 158、159 的移线，单条算术和为 $`-U_\chi+O(v^{-4})`$，绝对值 $`O(\sqrt v H)`$。这里 $`N<6v^3`$ 只改变对数导数界的常数，$`\varphi(N)/\varphi(v)\le6v^2`$。得到

```math
 \boxed{\displaystyle \frac{R_w(v)}n=
 \frac{2\sigma\mu(r)}{\varphi(v)}
 \sum_{\substack{\chi=\xi\psi\ \mathrm{as\ in}\ (1)}}
 c_\psi |U_\chi|^2+O(H^{-78}).}
```

若要保留 GRH 下的同高消去，可将这里的单平方换成 159 的两个平方之差除以 2。两窗都支撑在上述范围内，原权在和层等于 1，换窗论证相同。单平方本身没有同高消去，而且 $`\sum c_\psi=W(1)=0`$，所以不能逐项取正。回到 [139](139-local-root.md) 仍须扣除主弧并证明逐偶数下界。

[RatioMask.lean](../lean/RatioMask.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.RatioMask.expand、noPrincipal 核验特征展开和去主项，ratio、swap、lift、plus、forward、backward 核验分数及整数层，balance、splitSign 核验配平和奇偶系数。导子拆分、解析估计与渐近结论均为纸面。原题未证。
