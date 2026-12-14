# 015 · 素数反射下的平方根端点

2026-12-14 · [题面](../README.md) · [前一篇](014-parity.md) · [Lean](../lean/Endpoint.lean)

对每个充分大的整数 $`m`$，记 $`H=\log m`$、$`h=\log H`$、$`Z=H/h^2`$、$`P(x)=\mathbf1_{x\ {\rm prime}}\log x`$。下文求和 $`x+y=m`$ 只取正整数。令

```math
\delta=1-\frac{1+\log\log 2}{\log 2},\qquad
\alpha=2\log_2(1/\log 2)-1 .
```

数值约为 $`0.08607`$ 和 $`0.05753`$。这里及下文只有带下标的对数以 2 为底。

## 1. 结论

在 $`m^{1/4}\le D\le m^{2/3}`$、$`0\le r\le Z`$ 的全部范围内，一致有

```math
\boxed{\sum_{x+y=m}P(x)
 \left|\sum_{\substack{d\mid y\\D< d\le D e^r}}\mu(d)\right|
 \ll m h^{O(1)} H^{-\delta}(1+r)^{\alpha/2}.}
\qquad (1)
```

**应用。** 取 $`0<T\le Z`$、$`D=\sqrt m\,e^{-T}`$。在 [014 第 5.2 节](014-parity.md) 的权 $`W=P+E`$ 中，只保留 $`d>D`$ 的项，记为

```math
\Delta(y)=\mu^2(y)\sum_{\substack{d\mid y\\d>D}}
\mu(d)(\log y-2\log d)_+ .
```

则

```math
\boxed{(P*|\Delta|)(m)
\ll m h^{O(1)}H^{-\delta} T(1+T)^{\alpha/2}.}
\qquad (2)
```

事实上将正部写成从 0 到 $`T`$ 的积分，内层是 (1) 中的除数和乘以 $`2\mathbf1_{D^2 e^{2r}\le y}`$。在取绝对值后可以去掉这个共同的条件和 $`\mu^2(y)`$。因此 (1) 蕴含 (2)。当 $`T=B h`$、$`B>0`$ 固定时，右端为 $`O_B(mH^{-0.08})`$。即使 $`T=H^{0.08}`$ 仍是 $`o(m)`$。这里的绝对值在每一个 $`y`$ 上，保留了同一个整数内的除数符号。

以下为纸面证明。思路参考 [Ford 的除数区间问题](https://www.ford126.web.illinois.edu/wwwpapers/hxy2y.pdf) 和 [Granville、Koukoulopoulos、Maynard 的筛权矩研究](https://arxiv.org/abs/1606.06781)。这里还要筛掉 $`m-y`$ 的小因子，并在给定和数上控制一阶绝对矩。

## 2. 先对小素因子求带符号的和

写 $`z=e^Z`$。把 $`y`$ 写成 $`a`$ 乘以一个粗数，其中 $`a`$ 收集所有不超过 $`z`$ 的素因子及其重数，粗数的素因子全都大于 $`z`$。允许 $`a=1`$ 或粗数为 1。可略去 $`a>U=e^{K h Z}`$ 的整数，其中 $`K`$ 为足够大的绝对常数。它们的个数至多为

```math
m U^{-1/Z}\prod_{p\le z}(1-p^{-1+1/Z})^{-1}
\ll m H^{-K} Z^{O(1)} .
```

这是因为在这些素数上 $`p^{1/Z}\le e`$，高次幂项一致可和。又 $`P(x)\le H`$，除数和绝对值至多为 $`\tau(y)`$。用 Cauchy 和 $`\sum_{y\le m}\tau(y)^2\ll m H^{O(1)}`$，上述代价可小于 $`mH^{-10}`$。同一估计也允许略去 $`x\le m^{1/10}`$。

对每个剩下的 $`a`$，定义

```math
F_a(t,r)=\sum_{\substack{b\mid a\\t< \log b\le t+r}}\mu(b).
```

将 $`y=a u v`$，其中 $`u,v`$ 都是粗数。每个除数 $`d`$ 唯一写成 $`b u`$，$`b\mid a`$，此处 $`u`$ 在 $`y/a`$ 的除数中变化。因为 $`(u,b)=1`$，(1) 中的内和等于

```math
\sum_{uv=y/a}\mu(u) F_a(\log D-\log u,r).
```

到这里才用三角不等式。可能有贡献的 $`u`$ 满足 $`D/a< u\le D e^r`$，因此 $`u\ge m^{1/4-o(1)}`$，$`V=m/(au)\ge m^{1/3-o(1)}`$。下文可以放开对 $`u,v`$ 的平方自由限制，原式也允许 $`a`$ 带重数。

## 3. 两次上筛各省一个 Z

固定 $`a,u`$。对 $`v\le V`$ 要求 $`v`$ 为粗数，且 $`m-auv`$ 为超过 $`m^{1/10}`$ 的素数。取 $`Y=m^{1/100}`$，对 $`p\le z`$ 禁止 $`v\equiv0`$，对 $`p\le Y`$ 且 $`p\nmid au`$ 还禁止 $`auv\equiv m\bmod p`$。记不同禁类数为 $`\nu_p`$。如果某个素数处全禁，计数为零。否则由 [003 第 2 节](003-energy.md) 的局部 Parseval 论证和[加法大筛定理 1](https://www.renyi.hu/~gharcos/large_sieve.pdf#page=1)，计数至多为

```math
\ll (V+Q^2)\left(
\sum_{\substack{d\mid\prod_{p\le Y}p\\d\le Q}}
\prod_{p\mid d}\frac{\nu_p}{p-\nu_p}
\right)^{-1},\qquad Q=m^{1/10}.
```

去掉大小限制后，按括号内的权归一化，$`\log d`$ 的期望为 $`\sum_{p\le Y}\nu_p\log p/p\le4\log Y`$，所以至少一半权重保留。未截断乘积至少为

```math
\prod_{p\le z}(1-1/p)^{-1}
\prod_{p\le Y}(1-1/p)^{-1}
\prod_{p\mid mau}(1-1/p)^2
\gg Z H h^{-2}.
```

最后一个乘积吸收重合和退化的禁类。这里 $`mau\le m^2`$，按 $`p\le H`$ 与 $`p>H`$ 分开即得。乘上 $`P(x)\le H`$，固定 $`a,u`$ 的代价至多为 $`O(h^2 m/(auZ))`$ 乘以 $`|F_a|`$。

再筛 $`u`$。对 $`t=\log D-\log u`$ 轴上 $`[-r,\log a]`$ 内长度 $`\ell\le1`$ 的任意一段，所对应的 $`u`$ 落在某个 $`[R,eR]`$ 内，长度 $`O(R\ell)`$，且 $`R\ge m^{1/4-o(1)}`$。同样用 $`Q=m^{1/10}`$，只对 $`p\le z`$ 禁止零类，得

```math
\sum_{u\ {\rm rough\ in\ this\ interval}}\frac1u
\ll \frac{\ell}{Z}+m^{-1/30}.
```

端点任意开闭均可，单点也由误差覆盖。按 $`F_a`$ 的跳点和单位长度分段，段数 $`O(\tau(a)+H)`$，高度至多 $`\tau(a)`$。求和后误差可略，因为 $`\sum_{a\le U}\tau(a)^j/a\ll_j H^{O_j(1)}`$。于是 (1) 的左边至多为

```math
\ll m H^{-10}+
\frac{m h^2}{Z^2}\sum_{a\in\mathcal A}\frac1a
\int_{\mathbb R}|F_a(t,r)|\,dt ,
\qquad (3)
```

其中 $`\mathcal A`$ 是不超过 $`U`$ 且所有素因子不超过 $`z`$ 的正整数集合。

## 4. 在 Cauchy 两边放相反的权

令 $`w=1/(2\log 2)`$，$`\omega(a)`$ 为不同素因子的个数。将 (3) 的加权积分平方，上界为 $`S_0 S_2`$，其中

```math
S_0=\sum_{a\in\mathcal A}\frac{w^{-\omega(a)}}a
  |\{t:F_a(t,r)\ne0\}|,\qquad
S_2=\sum_{a\in\mathcal A}\frac{w^{\omega(a)}}a
  \int_{\mathbb R}|F_a(t,r)|^2\,dt .
```

前者只看支集。它包含于 $`2^{\omega(a)}`$ 个长为 $`r`$ 的区间的并，又包含于 $`[-r,\log a]`$。取两个上界的加权几何平均，得到

```math
S_0\ll (1+r)^\alpha(h Z)^{1-\alpha}
  \prod_{p\le z}\left(1+\frac{2^\alpha}{w(p-1)}\right)
\ll (1+r)^\alpha h Z^{1-\alpha+2^\alpha/w}.
\qquad (4)
```

后者保留符号。记 $`K_r(\xi)=\int_0^r e^{i\xi t}\,dt`$。Plancherel 后去掉 $`a\le U`$ 限制，每个素数的正次幂给出同一组平方自由除数，故

```math
S_2\le\frac1{2\pi}\int_{\mathbb R}|K_r(\xi)|^2
\prod_{p\le z}\left(1+\frac{w|1-p^{i\xi}|^2}{p-1}\right)\,d\xi.
```

对 $`\sigma=1+1/Z`$，乘积一致地

```math
\ll Z^{2w}|\zeta(\sigma+i\xi)|^{-2w}.
```

为看清一致性，取对数并用 $`\log(1+u)\le u`$。把 $`1/(p-1)`$ 换成 $`1/p`$ 只损失有界量。常数项用 Mertens，余弦项中把 $`1/p`$ 换成 $`1/p^\sigma`$ 的误差由 $`Z^{-1}\sum_{p\le z}(\log p)/p\ll1`$ 控制。加上 $`p>z`$ 的尾由 Chebyshev 和分部求和至多为常数乘 $`\int_Z^\infty e^{-v/Z}\,dv/v`$。补入对数欧拉乘积的高次项也只需有界量。

## 5. 倒数的积分和长窗口

需要对 $`0\le r\le Z`$ 一致证明

```math
\int_{\mathbb R}|K_r(\xi)|^2|\zeta(\sigma+i\xi)|^{-2w}\,d\xi\ll1.
\qquad (5)
```

令 $`M(t)=\sum_{n\le t}\mu(n)`$。这里用到 $`M(t)\ll t/\log^2(2t)`$，例如可由[这个更强的无条件估计](https://arxiv.org/abs/2208.06141)推出。将实函数 $`\mathbf1_{u\ge0}e^{-\sigma u}M(e^u)`$ 作傅里叶变换，对 $`\sigma>1`$ 逐项积分，恰得 $`1/((\sigma+i\xi)\zeta(\sigma+i\xi))`$。因此

```math
\int_{\mathbb R}\frac{|\zeta(\sigma+i\xi)|^{-2}}{\sigma^2+\xi^2}\,d\xi
=2\pi\int_0^\infty e^{-2\sigma u}|M(e^u)|^2\,du\ll1 .
```

取固定小常数 $`c>0`$。在 $`|\xi|\ge c`$ 上，用 $`|K_r|\le 2/|\xi|`$ 和 $`s^w\le1+s`$（$`s\ge0`$）即可。在 $`|\xi|\le c`$ 上，用 1 处的单极点得 $`|\zeta(\sigma+i\xi)|^{-1}\ll Z^{-1}+|\xi|`$。至 $`1/Z`$ 的一段用 $`|K_r|\le Z`$，其余用 $`2/|\xi|`$，两段的总贡献为

```math
\ll Z^{1-2w}+\int_{1/Z}^c \xi^{2w-2}\,d\xi\ll1
```

因为 $`w>1/2`$。这证明了 (5)，从而 $`S_2\ll Z^{2w}`$。

综合 (3) 至 (5)，注意 $`2^\alpha/w=2w`$ 且

```math
\frac{1-\alpha+2^\alpha/w+2w}{2}
  =2-\delta .
```

因此积分的一阶矩比所需的 $`Z^2`$ 小一个 $`Z^\delta`$ 因子，另有 $`(1+r)^{\alpha/2}`$ 和 $`h`$ 的幂。用 $`Z=H/h^2`$ 得 (1)。若 Cauchy 不配权、直接用 $`\alpha=1/2`$，同样的论证只给 $`(3/2-\sqrt2)/2`$ 的节省。

## 6. 核验范围和下一步

[Endpoint.lean](../lean/Endpoint.lean) 在 Lean 4.36.0、同 009 的 Mathlib 下严格通过，仅标准三公理。可运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Endpoint.lean
```

| 定理 | 核验范围 |
| --- | --- |
| BOC.Endpoint.ramp | 严格下截点和正部的区间长度公式 |
| BOC.Endpoint.window | 共同的上限条件在取绝对值后可删去 |
| BOC.Endpoint.cells | 按非零常值段应用带权 Cauchy，段长除以 $`a`$ 作测度 |
| BOC.Endpoint.euler | 有限子集的带符号和取模平方后，再对所有子集求和的欧拉乘积 |

分组、筛法、傅里叶积分和渐近合成仍是纸面证明。(2) 补上了 $`P*W`$ 中靠近平方根的部分。要判断有符号合数对 $`E*E`$ 与素数对的关系，还需处理 $`W*W`$ 中两端同时在平方根附近的项。即使两者相等到 $`o(m)`$，也仍须单独证明原题所需的逐偶数下界。
