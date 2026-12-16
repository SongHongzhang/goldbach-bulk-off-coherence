# 465 · 一条 Pascal 相位同时检验中心和全部移位

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightPotoo.lean)

[464](464-height-tody.md) 的路径和短环只要求输入是高素数的子集。这次只输入不超过 $`\sqrt n`$ 的素数，先构造同一多项式，再按整数位置取值。[430](430-height-gull.md) 中删去一个通过试除的大素数会直接破坏这一条件。

## 1. 两个位置共用一个相位

记 $`H=\log n,h=1+\log H,V=\{\pm 2^j:1\le j\le L\},N=2L`$。对 $`v=n`$ 或 $`n+\delta,\delta\in V`$，令 $`I_v`$ 为满足 $`\sqrt n<y,v-y\le n`$ 的所有奇数 $`y`$，$`m_v=|I_v|`$。这两个位置同时为素数的有序计数记为 $`R_v`$。从 [450](450-height-dipper.md) 的高素数表截到这里每个和数只损失 $`O(\sqrt n)`$ 项。

取 $`Q`$ 为不超过 $`\sqrt n`$ 的全部奇素数之积，定义有理多项式和相位

```math
 P(X)=\sum_{p\mid Q,\ p\ {\rm prime}}\frac1p\binom{X-1}{p-1},
 \quad F_v(X)=P(X)+P(v-X),\quad z_y=e^{2\pi i F_v(y)}.
```

次数至多 $`\lfloor\sqrt n\rfloor-1`$。对正整数 $`x`$，在模 $`p`$ 的多项式环内将 $`(1+Z)^{x-1}`$ 按 $`(1+Z)^p=1+Z^p`$ 分组，读 $`Z^{p-1}`$ 的系数即得

```math
 \binom{x-1}{p-1}\equiv [p\mid x]\pmod p.
```

所以 $`z_y`$ 的阶恰为 $`d_y=\gcd(Q,y(v-y))`$。分别在每个奇素数处清分母，该处的标记为零、一或二，不会因两次命中而消去。由于两数都在规定区间内，$`z_y=1`$ 当且仅当它们都是素数。

## 2. 非平凡相位只给单位

取 $`T=2^u\in[H^4,2H^4)`$，$`G_T(X)=1+\dots+X^{T-1}`$。在 $`\mathbb Q(e^{2\pi i/Q})`$ 上取整矩阵

```math
 Y_v=T I_n\oplus\mathrm{diag}_{y\in I_v}G_T(z_y).
```

若 $`d_y>1`$，取 $`Tc\equiv1\bmod d_y,c>0`$，则

```math
 G_T(z_y)G_c(z_y^T)=G_{Tc}(z_y)=1 .
```

因此全部奇有限处都是单位因子。在任一二进处以 $`v_2(2)=1`$ 归一化，有 $`n+R_v`$ 个指数 $`u`$，其余 $`m_v-R_v`$ 个为零。按[两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，距离一处有

```math
 \exp P_{\lambda,2}(Y_v)=m_v-R_v+(n+R_v)T^{-\lambda}. \qquad (1)
```

## 3. 实高度不必选择嵌入

非平凡相位的共轭均匀走过本原 $`d=d_y`$ 次根。令 $`T=dq+s,0\le s<d`$。先把本原根扩大到全部非平凡根。由正交性，按余数的出现次数求和，

```math
 \sum_{\xi^d=1,\ \xi\ne1}|G_T(\xi)|^2
 =d\{s(q+1)^2+(d-s)q^2\}-T^2=s(d-s)\le dT .
```

除以 $`\varphi(d)T^2`$，平均至多 $`O(h/T)`$。这里 $`d\le n^2`$，按素因子是否超过 $`H`$ 分开，小者用 Mertens 乘积估计，大者至多 $`2H/\log H`$ 个。对任一嵌入 $`\sigma`$ 写

```math
 \frac{\|\sigma Y_v\|_{\rm F}^2}{nT^2}=1+x+e_\sigma,
 \quad x=R_v/n,\quad 0\le e_\sigma,\quad
 \mathbb E_\sigma e_\sigma\ll h/T .
```

由 [107 式 (2)](107-marked-paths.md) 的两根筛，$`x\ll h^2/H^2`$。用 $`x-x^2\le\log(1+x+e)\le x+e`$，依[全嵌入平均对数](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L191-L239) 得

```math
 \boxed{2h_\infty(Y_v)=\log(nT^2)+R_v/n+O(h^4/H^4).} \qquad (2)
```

令 $`\Delta`$ 表示中心减全部移位的平均，$`M_{\rm arc}`$ 为原权在题面实际主弧的贡献。按 [003 第 4 节](003-energy.md) 和 [450](450-height-dipper.md) 的转移，充分条件为

```math
 \boxed{2\Delta h_\infty(Y)\ge
 \frac{1}{H^2}\left(\frac{\Delta M_{\rm arc}}n-\frac1{2304}\right)}
 \quad\text{对所有充分大偶数}. \qquad (3)
```

这里 (2) 误差乘 $`H^2`$ 后趋零。式 (1) 对 $`R_v`$ 递减，式 (2) 递增。仅用比较定理给每张表的上界不能相减得到 (3)。下一步检查相邻差分给出的多项式降次，特别是相同 $`y`$ 上移位前后标记重叠的精确条件。

Lean 核验 Pascal 同余、双标记、几何和整逆恒等式、余数平方和、上界和对数夹逼。数域、筛、全嵌入和向题面归约为纸面证明。
