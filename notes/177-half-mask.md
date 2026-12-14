# 177 · 同一列改权能避开双侧除数测试

2026-12-15 · [题面](../README.md) · [上篇](176-twin-rough.md) · [Lean](../lean/HalfMask.lean)

[176](176-twin-rough.md) 现在需要逐中心的有向下界。下面构造一列非负权，在两个坐标上共用。对所有邻近和数，它保留接近平方根的双侧除数测试。用它给粗数计数改权时，连每个非中心配对也只改动趋零量，但中心的素数对几乎全被删掉。

**模型的边界。** 除数测试施于筛选前的整数测度。筛选后另比较粗数的质量、各非中心配对和中心值。模型不能保留给定的素数对数权，也没有声称在某一端已经精确限为素数后仍通过所有测试。

## 1. 只在短半边改权

设 $`H=\log n,\ h=\log H`$，取充分大的偶数 $`n`$。写

```math
 z=n^{1/h^2},\qquad W=\prod_{\substack{p\le z\\p\nmid n}}p,\qquad
 b(x)=1+\lambda(x)\mathbf1_{x< n/2-\sqrt n}
                \mathbf1_{(x(n-x),W)=1}\quad(x\ge1),
```

其中 $`\lambda(x)=(-1)^{\Omega(x)}`$ 按重数计。以下 $`v`$ 遍历 $`|v-n|\le\sqrt n`$ 内的所有整数。若 $`x+y=v`$，两端不可能都在改权区，故

```math
 b(x)b(y)-1=(b(x)-1)+(b(y)-1),\qquad 0\le b(x)b(y)\le2.
 \qquad (1)
```

取任意固定 $`A,C>0`$，对任意区间 $`I\subset(0,v)`$，以及

```math
 U(x)=\sum_{\substack{d\mid x\\d\le D}}a_d,\qquad
 V(y)=\sum_{\substack{q\mid y\\q\le Q}}c_q,\qquad
 D,Q\le n^{1/2-3/\sqrt h},\quad
 |a_d|\le\tau(d)^C,\quad |c_q|\le\tau(q)^C,
```

将证明以下一致估计

```math
 \left|\sum_{x\in I\cap\mathbb Z}
    (b(x)b(v-x)-1)U(x)V(v-x)\right|\ll_{A,C} nH^{-A}.
 \qquad (2)
```

两列系数可以随 $`n,v`$ 变化。测试系数必须是分离的，任意依赖 $`d,q`$ 的联合系数不在此列。

## 2. 改动的范围和非中心配对

先不使用 (2)。改权位置要在 $`p\le z,\ p\nmid n`$ 处避开 $`0,n`$ 两类。由 [003 第 2 节](003-energy.md) 的大筛，

```math
 \#\{x:b(x)\ne1\}\ll \frac{n h^6}{H^2}.
 \qquad (3)
```

因为去掉整除 $`n`$ 的素数至多多花 $`(n/\varphi(n))^2\ll h^2`$，再用 $`(\log z)^{-2}=h^4/H^2`$。故任何 $`0\le f\le H`$ 的列满足 $`\sum_x|b(x)f(x)-f(x)|/n\ll h^6/H`$。同样，固定次幂 $`j\ge1`$ 下的矩差除以 $`nH^{j-1}`$ 也在这一误差内。

若 $`f,g`$ 均支撑在 [174](174-rough-pair.md) 的粗数上且在 $`[0,H]`$ 内，则对每个 $`v\ne n`$，

```math
 |F_v(bf,bg)-F_v(f,g)|\ll h^5/H .\qquad (4)
```

这里 $`F_v(f,g)=(f*g)(v)/n`$。按 (1) 只需计第一端落在改权区的配对，另一端交换即可。模 $`\ell\le n^{1/40}`$ 至少避开 $`0,v`$。模 $`\ell\le z`$ 再避开 $`n`$，若 $`\ell\mid n`$ 这与 0 相同。故在 $`\ell\nmid nv(n-v)`$ 时小素数段要避开三个类。若某处无类可用则计数为零。否则在小素数段用

```math
 1-\nu_\ell/\ell\ \le
 (1-1/\ell)^3
 (1-1/\ell)^{-\mathbf1_{\ell\mid n}-\mathbf1_{\ell\mid v}
                              -\mathbf1_{\ell\mid(n-v)}} .
```

这里 $`\nu_\ell`$ 是不同禁类数，该式由 $`1-j/\ell\le(1-1/\ell)^j`$ 得到。大素数段同理只需两类及 $`\ell\mid v`$ 的修正。大筛分母按 003 的乘积模型归一化后，对数期望至多 $`6\log(n^{1/40})< H/4`$，故分母不超过 $`\sqrt n`$ 的权重至少占一半。总计数至多

```math
 \ll\frac{n}{H^2\log z}\,
 \frac n{\varphi(n)}\frac v{\varphi(v)}
 \frac{|n-v|}{\varphi(|n-v|)}\ll\frac{n h^5}{H^3}.
```

乘 $`H^2/n`$ 即得 (4)。这一步在 $`v=n`$ 失去第三个禁类。

## 3. 中心会发生什么

令 $`P,T_1,T_2`$ 如 176。中心上的素数对若有一端落在短半边，那一端的两个互素条件自动成立，刘维尔值为负，配对被删。其余第一端在 $`[n/2-\sqrt n,n/2+\sqrt n]`$ 中，故

```math
 F_n(bP,bP)\ll H^2/\sqrt n .
```

把 176 的三份粗数计数都用这同一个 $`b`$ 改权，记结果为 $`Z_b`$。由该文的配对恒等式和本文 (1)及 $`AW(v)\ll1`$（此处 $`W(v)=v/\varphi(v)`$），

```math
 Z_b\le F_n(bP,bP)+2AF_v(bT_1,bT_2)
 \ll H^2/\sqrt n+(d_1+1/H)(d_2+1/H).
```

即使取任意趋零的两段宽度，比较式也可被压低。并且可选实际中心使 $`F_n(P,P)`$ 和 $`M_n(n)/n`$ 都趋向无穷。在 [175 第 2 至 4 节](175-rough-mean.md) 的倍数上，$`F_n(P,P)`$ 平均为 $`W_D+o(1)`$，其中 $`W_D\to\infty`$。单项 $`O(h)`$，而 $`|\Delta|`$ 的平均为 $`o(k^{-A})`$，$`k=\log h`$，任意固定 $`A`$ 均可。因 $`h/W_D\ll k`$，去掉 $`|\Delta|>1`$ 的项仍可找到 $`F_n(P,P)\ge W_D/2`$ 的中心。此时 $`\mathfrak S(n)\gg W_D`$，$`M_n(n)/n\to\infty`$。由 003 的配对筛界保留局部乘积，再用 [004](004-truncation.md)，原来的素数移位平均有界。所以即使保留全部邻近非中心配对到 (4) 的精度，也不能仅凭 (2) 和 (3) 推出所需的分组下界。

## 4. 允许剩余类随模数变化

为证明 (2)，先说明 [014 第 3 节](014-parity.md) 的一项扩展。对 $`X\to\infty`$，$`L=\log X`$，取

```math
 F(t)=\sum_{u s=t,\ u\le X^{3/4}}\gamma_u\lambda(s),
 \qquad |\gamma_u|\le\tau(u)^J
```

和任意区间 $`I'\subset(0,X)`$。给定 $`A,J>0`$，取足够大的 $`B`$，则

```math
 \sum_{l\le\sqrt X/L^B}\tau(l)^J
 \max_{(a,l)=1}\left|\sum_{t\in I',\ t\equiv a\bmod l}F(t)\right|
 \ll_{A,J}XL^{-A}. \qquad (5)
```

014 的陈述只取固定剩余 $`X`$。这里补足取最大值所需的两处改动。对任意一组剩余类 $`a_l`$，无需互素，令

```math
 R(t)=\sum_{l\le\sqrt X}\tau(l)^j\mathbf1_{t\equiv a_l\bmod l}
```

其中 $`j`$ 固定。由中国剩余定理，

```math
 \sum_{t\le X}R(t)^2
 \le\sum_{l,r\le\sqrt X}\tau(l)^j\tau(r)^j
      \left(\frac X{[l,r]}+1\right)\ll_j X L^{O_j(1)} .
```

第一项按最小公倍数 $`b\le X`$ 合并，权重至多 $`\tau(b)^{2j+2}`$，第二项直接用除数矩。因此对任意含 $`O(XL^{-K})`$ 个整数的端点集 $`\mathcal I`$，

```math
 \sum_{t\in\mathcal I}\tau(t)^{J+1}R(t)
 \le|\mathcal I|^{1/4}\left(\sum_{t\le X}\tau(t)^{4J+4}\right)^{1/4}
                    \left(\sum_{t\le X}R(t)^2\right)^{1/2}
 \ll X L^{-K/4+O_{j,J}(1)} .
```

这替代 014 式 (3)，用于删短端和分盒边界。取 $`K=0,j=2J`$ 时还给出加入 $`\tau(l)^J`$ 所需的平凡加权和界。

其余步骤逐项沿用 014。先不加外层除数权。$`u\le L^M`$ 时，互素类要求 $`(u,l)=1`$，用该文式 (2) 对 $`\lambda`$ 取单位类最大值。另一段按公比 $`1+L^{-K}`$ 分盒，删去的端点用上一估计。完整小盒满足 $`U>L^M`$、$`S\gg X^{1/4}/L^K`$，其中 $`U,S`$ 为相应变量尺度。用特征正交展开后，$`a_l`$ 只产生模为 1 的因子。对大导子用 014 第 3.2 节的乘法大筛，对小导子含主特征用同节的刘维尔消去。先选 $`K`$，再选 $`M`$ 和小导子分界的对数幂，最后选 $`B`$。将任意对数节省的无权和与上面的双倍除数权平凡界做 Cauchy 得 (5)。所用关于 $`\lambda`$ 的分布输入、来源与假设见 [014 第 3.1 节](014-parity.md)，尚未本地形式化。

## 5. 合并两个不同的平移

按 (1) 只处理第一端的改动，短半边限制并入区间。对 $`x`$ 与 $`n-x`$ 各自的互素指示，用至多 $`m=\lceil h^{3/2}\rceil`$ 个素因子的容斥截断。涉及的平方自由除数都不超过 $`z^m\le n^{2/\sqrt h}`$。

说明截断误差。若整数有 $`j`$ 个来自 $`W`$ 的不同素因子，误差绝对值至多 $`\binom{j}{m+1}`$。任一侧出现 $`m+1`$ 个这样的因子的点数至多

```math
 n\,\frac{(\sum_{p\le z}1/p)^{m+1}}{(m+1)!}
 \ll_A n H^{-A}
```

对任意固定 $`A`$ 成立，这是用实际正整数范围不超过 $`n`$，再对每个除数数其倍数。截断权及原有系数总共由 $`\tau(x)\tau(n-x)\tau(v-x)`$ 的固定次幂控制，用 Cauchy 和固定阶除数矩即可。两个截断独立，保留了分离系数。

把 $`x`$ 侧截断合并入 $`U`$，得到 $`U'(x)=\sum_{d\mid x}a'_d`$，其中 $`d\le n^{1/2-1/\sqrt h}`$，$`|a'_d|`$ 由固定除数幂控制，因为按最小公倍数分组。另一侧保留 $`r\mid W`$、$`r\mid n-x`$。对 $`q\mid v-x`$ 写

```math
 c=(q,v),\quad q=cl,\quad v=cX,\quad x=ct.
```

于是 $`(l,X)=1`$，$`t\equiv X\bmod l`$。又因 $`(r,n)=1`$，若有解则 $`(r,c)=1`$，且 $`ct\equiv n\bmod r`$。两式若相容就给出模 $`[l,r]`$ 的一个单位类。对相同最小公倍数 $`b_0`$，可能的 $`l,r`$ 至多 $`\tau(b_0)^2`$ 种，允许单位类各不相同。模数受限于

```math
 [l,r]\le Q z^m/c\le n^{1/2-1/\sqrt h}/c\le\sqrt X/(\log X)^B .
```

对每个固定 $`c`$，利用 $`d\mid ct`$ 等价于 $`d/(d,c)\mid t`$，将 $`\lambda(t)U'(ct)`$ 写成第 4 节的卷积，系数为

```math
 \gamma_u=\lambda(u)\sum_{d/(d,c)=u}a'_d,\qquad
 |\gamma_u|\le\tau(c)^J\tau(u)^J
```

其中 $`J`$ 为足够大的固定常数。关键是它不依赖 $`l,r`$。若 $`c\le n^{1/10}`$，则 $`u\le X^{3/4}`$，由 (5) 每个 $`c`$ 合计至多 $`\tau(c)^{O_C(1)}(v/c)H^{-A'}`$，可任取固定 $`A'`$。若 $`c>n^{1/10}`$，直接用第 4 节的平凡加权和，卷积逐点仍由固定除数幂乘 $`\tau(c)^J`$ 控制。因 $`c\mid v`$，

```math
 \sum_{c\mid v}\frac{\tau(c)^J}{c}\ll_J H^{O_J(1)},\qquad
 \sum_{c\mid v,\ c>n^{1/10}}\frac{\tau(c)^J}{c}\le n^{-1/10+o(1)} .
```

故得 (2)。

## 6. 需要怎样的新信息

这类除数测试能比较整数测度，却不能确认筛选后仍保有足够多的互补素数。上述模型对真正的素数权改动很少，但在中心触及几乎每个素数对。下一步要把一端已筛到素数时的算术信息加入测试，先问在对端仍为短除数和时，它能否探测这次改动。

[HalfMask.lean](../lean/HalfMask.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 上通过严格核验。`BOC.HalfMask.cutoff`、`centre`、`expand`、`signed` 给出短半边与交叉项消去，`incidence` 给出关联数二次矩展开，`congruences` 核验合并后的单位条件，`three` 核验三个不同禁类的基数，`budget` 给出删去非负量的方向。仅用标准三公理范围内的公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/HalfMask.lean
```

除数分布、筛界和模型的渐近比较为纸面论证。模型没有反驳原命题。
