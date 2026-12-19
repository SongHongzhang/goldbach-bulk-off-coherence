# 815 · 用一张共同输入表读出剩余频率的秩差

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightBandInput.lean)

[814](814-height-arcband.md) 可以移走一批有理频率，但逐个选择傅里叶坐标未必给出整数映射。这里把短分母近似放到输入端。所有大分母、所有步、两端的秩计数都沿用 [803](803-height-stepedge.md) 的同一套规则。

## 1. 一张有理表

取 814 的 $`X=H^A`$，$`A>2`$ 固定，$`R=\exp(c_A\sqrt H)`$，$`\mathcal U`$ 为该文的短分母频带。取 $`I=[\sqrt n,n]`$，对 $`x\in I`$ 写

```math
 W(x)=\sum_{d\le X}\frac{\mu(d)c_d(x)}{\varphi(d)},\qquad
 p_x=\frac{105 W(x)}{\log x},\qquad
 p_x^*=\max(-1,\min(1,p_x)).
```

区间外 $`p,p^*`$ 都为零。令 $`h`$ 为 $`n`$ 的二进制位数，$`a`$ 为调权真表。逐项定义

```math
 f_x=h^{-8}\left\lfloor h^8(a_x+1_I(x)-p_x^*)\right\rfloor .
```

区间内 $`0\le a_x\le105`$，故 $`0\le f_x\le107`$。区间外保持原值，包括三个标记，整表都在 $`[0,140]`$ 内。输入精度只用 $`O(\log H)`$ 位。以下不要求判定实端点取整的算法，换成误差至多 $`2h^{-8}`$ 的同网格近似且保留值域也可以。

沿用 [811](811-height-oddwave.md) 的双线性实读数，分母一直固定为原表平方和 $`D`$。令 $`\widetilde{\mathcal A}(f,g)`$ 为 [798](798-height-blindlist.md) 在 803 两邻点规则下的归一秩差。第一点用 $`f`$ 选坐标，第二点用 $`g`$ 选坐标。记单参数为两端相同。则

```math
 \boxed{\begin{aligned}
 \widetilde{\mathcal A}(f,g)&=\mathcal A_{\mathcal U^c}(a,g)+O_A(H^{-3}),\\{}\widetilde{\mathcal A}(f)&=\mathcal A_{\mathcal U^c}(a)+O_A(H^{-3}).
 \end{aligned}} \qquad (1)
```

首式对所有 $`g\in[0,140]^{n+1}`$ 同时成立。第二式结合 814，得到

```math
 \frac{J(n)}n\ge 2\widetilde{\mathcal A}(f)-o(1).
```

因此一个有余量的充分条件是

```math
 \boxed{\text{待证}\qquad
 \widetilde{\mathcal A}(f)\ge -1/4608
 \quad\text{对每个充分大的偶数}.} \qquad (2)
```

这里 $`\widetilde{\mathcal A}(f)=HZ(r_+-r_-)/(kD)`$。两点使用同一整数坐标投影，$`r_\pm`$ 为部分置换的秩，在所有域上相同。未减去两份各自估计的秩上界。

## 2. 一个输入同时近似所有频带

写 $`\widehat v(t)=(H/n)\sum v_x e(-xt)`$。对 $`t=k/q`$，它给出 [811](811-height-oddwave.md) 的 $`V_q(v)`$ 在本原频率上的归一傅里叶系数。对每个窗口内的 $`q`$ 以及任意固定 $`N>0`$，

```math
 \sum_{\substack{k\bmod q\\(k,q)=1}}
 \left|\widehat p(k/q)-1_{\mathcal U}(k/q)\widehat a(k/q)\right|^2
 \ll_{A,N} H^{-N}. \qquad (3)
```

先不截幅。设 $`B(t)=n^{-1}\sum_{x\in I}(H/\log x)e(-xt)`$。展开 Ramanujan 和，

```math
 \widehat p(t)=105\sum_{d\le X}\frac{\mu(d)}{\varphi(d)}
 \sum_{b\bmod d}^{*}B(t-b/d).
```

由几何和及单调分部求和，$`|B(t)|\ll\min(1,1/(n\|t\|))`$。若 $`t=b/d+z/n`$，$`|z|\le R`$，则仅有一个近项。该项中的 $`B(z/n)=I_n(z)+O((1+R)/n)`$，由 Riemann 和的总变差界即得。其余中心距离至少 $`1/(2X^2)`$，合计 $`O(X^3/n)`$。因此由 814 第 2 节，频带内误差至多 $`H^{O_A(1)}(1+R)\exp(-\eta_A\sqrt H)`$。每个 $`q`$ 在频带内只有 $`O(X^2(1+R))`$ 项，$`c_A<\eta_A/5`$ 足够。

对频带外，固定一个中心 $`b/d`$，按 $`n\|k/q-b/d\|`$ 的整数部分分组。每组至多常数个点，因 $`q< n`$。由平方衰减，$`B`$ 的模方和为 $`O(1/R)`$。所有中心的系数绝对值和至多 $`105X`$，用三角不等式合计得模方和 $`O(X^2/R)`$。指数宽度保证 (3) 对任意 $`N`$ 成立。这里没有沿用 814 中任意窄的对数幂宽度。

## 3. 截幅、平移底值和舍入

定义 $`T(x)=\sum_{u\mid x,\ u\le X}\mu^2(u)`$。把平方自由 $`d`$ 写成 $`uv`$，其中 $`u=(d,x)`$，则 $`\mu(d)c_d(x)/\varphi(d)=\mu(u)/\varphi(v)`$。由 $`\sum_{v\le X}1/\varphi(v)\ll\log(2X)`$ 得

```math
 |W(x)|\ll T(x)\log(2X).
```

对每个固定正整数 $`j`$，用最小公倍数统计共同倍数，去掉各因子大小的限制后，

```math
 \frac1n\sum_{x=1}^n T(x)^j
 \le\sum_{u_1,\ldots,u_j\le X}
 \frac{\prod_i\mu^2(u_i)}{\mathrm{lcm}(u_1,\ldots,u_j)}
 \le\prod_{\ell\le X\ {\rm prime}}\left(1+\frac{2^j-1}\ell\right)
 \ll_j(\log(2X))^{2^j-1}.
```

最后用 [733 第 2 节](733-height-jackdaw.md) 的素数倒数和。取 $`j\ge2`$ 足够大，由 $`|p-p^*|^2\le |p|^j`$，得到对每个固定 $`N`$，

```math
 \frac1n\sum_x |p_x-p_x^*|^2\ll_{A,N} H^{-N}.
```

用 $`\|\,\cdot\,\|_*`$ 表示模 $`q`$ 取均方根。任意输入误差 $`v`$ 满足

```math
 \|V_q(v)\|_*\ll H\left(\frac1n\sum_x |v_x|^2\right)^{1/2}.
```

因为每个余类至多 $`K_q+1`$ 项，折叠后除以 $`K_q/H`$，本原投影为收缩。因此截幅误差仍比任意固定对数负幂小。舍入只付 $`O(H^{-7})`$。

加入的底值 $`1_I`$ 须在取步差后估计。原整数线上 $`\Delta_s 1_I`$ 只在两段各长 $`s`$ 的端部非零，平方和至多 $`2s`$。取步差与按余类折叠交换，也与本原投影交换。在上式中允许将输入区间向外各延长 $`\sqrt n`$，每类项数仍为 $`O(K_q)`$。故

```math
 \|\Delta_s V_q(1_I)\|_*\ll H\sqrt{s/n}\ll Hn^{-1/4}.
```

这个论证不要求底值本身的未差分折叠很小。

## 4. 读回整数秩差

以 $`P_q`$ 记本原频率中保留 $`\mathcal U^c`$ 的实正交投影。综合 (3) 和第 3 节，对所有步和分母，

```math
 \|\Delta_s V_q(f)-P_q\Delta_s V_q(a)\|_*\ll_A H^{-7}.
```

两者以及有界探测表 $`g`$ 的步差范数至多 $`O(H)`$。将一端替换，或将两端都替换，按 Cauchy 和 811 式 (1) 最多付 $`O_A(H^2 H^{-7}H)=O_A(H^{-4})`$。因 $`P_q`$ 与所有反射交换，只替换一端也自动在第二端保留同一批频率。两端都用 $`f`$ 时则直接得到第二式所需的实读数。

最后按 803 第 3 节与 [801 第 4 节](801-height-steppair.md) 的尺度，套用 798 对两实表同时成立的清单界，归一误差 $`O(H^{-3})`$，得 (1)。选坐标之后才读部分置换，没有将实投影 $`P_q`$ 用作分点的整映射。

**核验与边界。** 一般结论为纸面证明。Lean 辅助核验端部、截幅、值域、双线性误差与传递常数。实验核 18,000 组局部因子及短除数上界、243 次步差端部计数、4,131 个折叠交换式。仍未证明 (2)。下一步固定第二端的一个位置，检验移走短分母后第一端还留下哪些算术项，尤其是中心命中与非零倍数之差。
