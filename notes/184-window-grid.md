# 184 · 例外集降到三分之一次幂，固定中心用更短的模数

2026-12-16 · [题面](../README.md) · [上篇](183-local-smith.md) · [Lean](../lean/WindowGrid.lean)

本篇给出两项纸面改进。统计例外时，使用 Droll 对**加权表示数**的双向估计。先指定一个可能例外的偶数时，改用 [137](137-short-grid.md) 的局部均方，能将 [097](097-jacobi-prune.md) 中共用的素数模数从 $`n^{9/20}`$ 降到 $`n^{3/8}`$ 乘对数幂。后一个结论不需要 Droll 的结果。两项论证均按 [095](095-half-arc.md) 的 Dirichlet GRH 输入书写。

## 1. 从加权表示数到题面例外

令 $`H=\log n,h=\log H`$，$`n\le m\le 2n`$。沿用 [096](096-step-recovery.md) 的记号

```math
 R_\Lambda(v)=\sum_{a+b=v}\Lambda(a)\Lambda(b),\qquad
 D(v)=\frac{R_\Lambda(v)-v\mathfrak S(v)}n,\qquad
 \mathcal D_m D=D(m)-\frac1{2L_m}\sum_{j=1}^{L_m}(D(m+2^j)+D(m-2^j)).
```

$`J(m)`$ 表示题面已截平的次弧余项。该文式 (2) 给出

```math
 J(m)/m=\Delta(m)+(n/m)\mathcal D_m D+O(1/h),\qquad
 \Delta(m)=\mathfrak S(m)-M_m(m)/m\ge-o(1).
 \qquad (1)
```

[Droll 定理 4.4(2)](https://hexagonmath.org/pdf/2611.01394v1#page=18) 及其 [Lean 声明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/lean/Goldbach/GeneralAsymptotic.lean#L19-L24) 对每个固定 $`\theta>1/3`$ 给出 $`\delta>0`$。除去 $`[X,2X]`$ 中至多 $`O_\theta(X^\theta)`$ 个整数，有

```math
 \left|R_\Lambda(v)-v\sum_{q\le X^{1/3}}
  \frac{\mu^2(q)c_q(v)}{\varphi(q)^2}\right|\le X^{1-\delta}.
```

这一项使用论文第 2.2 节的截断。若只知道没有素数表示的偶数个数，就无法控制 (1) 中移位的上偏。这里也不能据此推出 [Zhou 等](https://hexagonmath.org/pdf/2612.01454v1#page=2) 所研究的整段平方和界。

取 $`\sigma=1/2`$。因 $`c_p(v)`$ 在 $`p\mid v`$ 时为 $`p-1`$，否则为 $`-1`$，

```math
 \sum_q q^\sigma\frac{\mu^2(q)|c_q(v)|}{\varphi(q)^2}
 \ll \prod_{p\mid v}(1+O(p^{-1/2}))=X^{o(1)}.
```

整除 $`v`$ 的素数至多 $`O(\log X)`$ 个，按整数从小到大求和已足够。故补尾后的归一化误差至多 $`X^{-1/6+o(1)}`$。用有限个二进区间覆盖 $`[n/2,3n]`$，除去至多 $`O_\theta(n^\theta)`$ 个整数后有 $`|D(v)|\ll n^{-c_\theta}`$，其中 $`c_\theta>0`$。把例外集平移回各中心只需 $`O(H)`$ 次。取 $`1/3<\theta<1/3+\varepsilon`$，由 (1) 得

```math
 \boxed{\#\{m\in[n,2n]:2\mid m,\ J(m)/m<-1/1152\}
       \ll_\varepsilon n^{1/3+\varepsilon}.}\qquad (2)
```

这是 [096 式 (3)](096-step-recovery.md) 的改进，仍可能留下孤立点。[136](136-peak-cover.md) 已处理接近主弧上界的受限族，那里无须重新加入对差额大小的限制。

## 2. 指定一个中心之后

固定偶数 $`m`$，记 $`V_m=\{m\}\cup\{m\pm2^j:1\le j\le L_m\}`$。取 [097 第 1 节](097-jacobi-prune.md) 的实光滑窗 $`W`$，在 $`[-2,2]`$ 上为 1，支撑在 $`[-3,3]`$，积分为零。令

```math
 Y=\sqrt n,\qquad n^{3/8}\le Q\le n^{1/2-\kappa},\qquad T=Y/Q ,
```

其中 $`0<\kappa<1/8`$ 固定。对 $`Q< q\le2Q`$ 的素数删去整除任一 $`v\in V_m`$ 者，其余均匀平均。沿用 [096](096-step-recovery.md) 模 $`q`$ 的核

```math
 K_{q,v}(x,y)=\mathbf1_{x+y\equiv v}
 -\frac{3-\mathbf1_{x\equiv v}-\mathbf1_{y\equiv v}-\mathbf1_{x+y\equiv0}}{q-1}
 +\frac{2(q-2)}{(q-1)^2}.
```

定义

```math
 B_q[m;v]=\frac1n\sum_{\substack{1\le x,y\le3n\\q\nmid xy}}
 \Lambda(x)\Lambda(y)W((x+y-m)/Y)K_{q,v}(x,y).
```

则有某个 $`c=c(\kappa)>0`$ 使

```math
 \boxed{\displaystyle
 \mathbb E_q\max_{v\in V_m}|B_q[m;v]-D(v)|^2
 \ll_{\kappa,W} H^5\frac{Y^{3/2}}{Q^2}+n^{-c}.}
 \qquad (3)
```

特别地，$`Q=n^{3/8}H^{5/2+\varepsilon}`$ 即可使 (3) 趋零。若只恢复带符号的组合 $`\mathcal D_m`$，第一项中可改用 $`H^4`$，故 $`Q=n^{3/8}H^{2+\varepsilon}`$ 已足够。这里先定中心，好的模数集合可以依赖它。

## 3. 只为窗口内的误差付费

[137 式 (1)](137-short-grid.md) 用于 $`|a-m|\le 4Y`$ 内所有偶数，给出

```math
 \sum_{|a-m|\le4Y}|D(a)|^2\ll H^3\sqrt Y.\qquad (4)
```

从素数换到素数幂逐点只多 $`O(n^{-1/2}H^2)`$。奇数处一端须为 2 的幂，贡献更小。固定 $`v\in V_m`$。在 $`x+y=v+tq`$ 中，$`t=0`$ 的权为 1。其余 $`0<|t|\le5T`$ 的 $`tq`$ 相异，因为 $`5T< Q`$。用 [096 的有限引理 recover](../lean/StepRecovery.lean)、(4) 及剩余素数个数 $`\gg Q/H`$，

```math
 \mathbb E_q\left|\sum_{t\ne0} W((v+tq-m)/Y)D(v+tq)\right|^2
 \ll TH^4\sqrt Y/Q=H^4 Y^{3/2}/Q^2 .
```

核中的常数修正对 $`D`$ 的贡献由 (4) 及 Cauchy 一致至多 $`O(H^{3/2}Y^{3/4}/Q)`$。对奇异级数的常数修正沿用 096 第 4 节，为 $`O(n^{o(1)}\sqrt Y/Q+Y^2h/(nQ))`$。其余三个同余修正及补删非单位的代价至多 $`O(TH^2/Q+TH^2/n)`$。这些估计都允许 $`v=m`$ 本身为例外。

## 4. 先补全模数再展开平方

还要使整条短数列的奇异级数和趋零，包括 $`t=0`$。写 $`U_\rho(s)=W(\rho s+(v-m)/Y)`$。在 $`1\le\rho\le2`$ 上，这些函数及关于 $`\rho`$ 的一阶导数均有零积分、一致紧支撑和一致的各阶光滑界。暂固定其中一个函数 $`U`$。按 096 第 3 节，去掉绝对常数后要估计

```math
 \sum_d f(d)F_d(q),\quad f(d)=\prod_{\ell\mid d}\frac1{\ell-2},\qquad
 F_d(q)=\sum_{d\mid v+2rq} U(2r/T)
```

的均方，$`d`$ 取奇平方自由数。用 $`v/n`$ 代替 $`(v+tq)/n`$ 的代价为 $`O(T^2Qh/n)`$。$`d>T^2`$ 的尾逐点为 $`O(T^{-1}n^{o(1)})`$，由每个整数的约数个数界得到。$`d\le D_0=\sqrt T`$ 时，Poisson 求和的零频为零，余频任意省幂。

中段不能照搬 096 中的 $`T^4\le\sqrt{Q/3}`$。改在每个 $`d`$ 项上乘 $`\mathbf1_{(q,d)=1}`$。原素数上这不改值，因 $`T^2< Q`$。对中段**整和的平方**，把素数放宽到区间内的全部整数，平均只损失 $`O(H)`$。

展开平方。固定 $`d_i,r_i`$，记 $`g_i=(d_i,v),e_i=d_i/g_i`$。可行时 $`r_i=g_i s_i`$ 且 $`2s_i q\equiv-v/g_i\bmod e_i`$，故 $`q`$ 至多被限定到模 $`[e_1,e_2]`$ 的一个单位类。另须与 $`d_1d_2`$ 互素。对额外的素因子容斥，每个区间计数与完整周期密度乘区间长度之差至多 $`\tau(d_1d_2)`$。这一步不要求完整周期短于区间。因 $`\sum f(d)\le n^{o(1)}`$，所有计数误差在整数均方中共

```math
 O(n^{o(1)}T^2/Q).
```

完整周期项等于条件在单位类上的期望乘 $`\varphi([d_1,d_2])/[d_1,d_2]`$。为界其绝对值，置 $`c'=(e_1,e_2)`$。给定 $`q\bmod c'`$ 后两个余下模坐标独立。对单个 $`e_i`$，可用的 $`s_i`$ 落在模 $`c'`$ 的一个单位类并与 $`e_i/c'`$ 互素，命中概率为 $`\varphi(c')/\varphi(e_i)`$。容斥后在各数列上以零积分和总变差界住带权和，故条件期望绝对值至多 $`n^{o(1)}c'/e_i`$。与 096 同样，写 $`e_i=c'b_i`$，对 $`b_i>D_0/(g_i c')`$ 用平方倒数尾界。总量至多

```math
 n^{o(1)}\sum_{g_1,g_2\mid v}\sum_{c'\ge1}
 \frac{\min(1,g_1c'/D_0)\min(1,g_2c'/D_0)}{g_1g_2(c')^2}
 \ll n^{o(1)}/D_0 .
```

因此奇异级数部分的均方至多 $`n^{o(1)}(T^{-1/2}+T^2/Q)`$。按 097 第 1 节的微积分不等式对 $`\rho`$ 取上确界，再代回 $`\rho=q/Q`$。这两项在给定范围内都有幂次节省。对每个 $`v`$ 的平方求和多付 $`O(H)`$，得到 (3)。若只求中心减平均，由 Jensen 不必付这一步的损失。

## 5. 含义与验证范围

如果某个指定偶数确实违反冻结下界，(1) 与 (3) 迫使几乎全部这些较小的素数模数上 $`\mathcal D_m B_q<-1/2304`$。尚不能排除它们同时为负。这个模数缩短不意味着统一消除了例外点。

Droll 的 [重建说明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/VERIFY.md) 使用 Lean 4.33.1。[OpenAI 的 ERH 稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L104-L117) 及其 [原始特征零点声明](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L176-L208) 可对照 095 的前提。这里没有把这些外部源码当成本地新验收模块。正文的估计及归约为纸面推导。[WindowGrid.lean](../lean/WindowGrid.lean) 在 Lean 4.36.0 严格通过七条声明，涉及平移并集、误差合并、尾和、同余、补全模数及指数核算，公理仅在标准三公理范围内。
