# 037 · 同一本原特征在不同分母和移位上的权重

2026-12-14 · [题面](../README.md) · [前一篇](036-arc-list.md) · [Lean](../lean/ArcLift.lean)

[036](036-arc-list.md) 的表只含对数幂个本原特征，但这个上界比移位总数还大。能利用的是单个导子的出现频率。为此要把每个表项的贡献用**不依赖移位**的一份能量控制，并使全部能量的和足够小。

## 1. 结论

沿用 036 的 $`n,m,H,h,Q,X,n_k,\mathcal E_n`$ 和两端的参数 $`a,b,s`$。写 $`H_*=\log n`$、$`h_*=\log H_*`$。记 $`d_{\rm odd}`$ 为导子 $`d`$ 的最大奇因子。对于 036 第 1 节剩余的第二项，有以下纸面归约。

- **中心和移位。** 分子投影中，由本原特征 $`\xi`$ 诱导到模 $`k=dr`$ 的项可以替换为

```math
 \boxed{\displaystyle
 \frac{\tau(\overline\xi)}{\varphi(k)}\mu(r)\overline{\xi(r)}
 F_{a,n}(\xi,t).}
 \qquad (1)
```

这里 $`\tau(\overline\xi)`$ 是 Gauss 和，整数作参数的 $`\tau(r)`$ 仍表示约数个数。$`F_{a,n}`$ 在下节定义，所有移位共用同一个函数。对单个 $`m`$ 的两侧替换，总误差 $`O(H^{-1/2})`$。非零项要求 $`r`$ 平方自由且 $`(r,d)=1`$。

- **只对移位。** 取固定 $`B>1`$。在 (1) 中，两端均可删去满足

```math
 \log d_{\rm odd}\ge h_*^B
 \qquad (2)
```

的特征。对全部移位取带权平均，代价为 $`O_B(h_*^{6-B/2})`$。例如 $`B=2^{26}`$ 时，乘上 [032](032-four-factors.md) 的检验指数后仍趋于零。这个阈值最终小于任意固定正幂的 $`n`$。更具体地，若把 (2) 的右边改为 $`H_*^\gamma`$，$`0<\gamma<1`$ 固定，代价为 $`O_\gamma(h_*^6 H_*^{-\gamma/2})`$。

第二条不删中心项，也不限制导子中 2 的幂次。弧外积分保持原状。

## 2. 拆出本原特征

令 $`A_{a,m}(x)`$ 表示 [033](033-rational-twist.md) 使用 $`W`$ 时 $`T_a`$ 在整数 $`x`$ 上的系数，去掉外面的 $`H/m`$。即只在 $`1\le x\le m`$ 取

```math
 A_{a,m}(x)=\sum_{\substack{pu=x,\ m^\alpha < p\le m^a\\u\ge m^\alpha}}W(u),
 \qquad W(u)=\sum_{lj=u}\mu(l)j^{-s/H}.
```

这里 $`p`$ 始终为素数，选择至多 $`1/\alpha`$ 个。对 $`1\le v\le Q`$，设

```math
 F_{a,m,v}(\xi,t)=\frac{vH}m\sum_{y\le m/v}
 A_{a,m}(vy)\xi(y)e(tvy/m),\qquad
 F_{a,m}=F_{a,m,1}.
```

按惯例非单位处特征取零。令 $`\chi`$ 是 $`\xi`$ 在模 $`k=dr`$ 上的诱导特征，$`D_{a,k,\chi}`$ 是 [034](034-arc-sieve.md) 的投影。精确地有

```math
 D_{a,k,\chi}(t)=
 \frac{\tau(\overline\xi)}{\varphi(k)}
 \sum_{v\mid r}\mu(r/v)\overline{\xi(r/v)} F_{a,m,v}(\xi,t).
 \qquad (3)
```

事实上，对分子 $`c`$ 用 $`\overline{\xi(c)}`$ 后只需再限制 $`(c,r)=1`$。容斥取 $`c=(r/v)b`$，则 $`b`$ 跑模 $`dv`$ 的全部类。在模 $`d`$ 的每类上求和 $`e(bx/(dv))`$ 得到条件 $`v\mid x`$ 和倍数 $`v`$。余下由[本原 Gauss 和定理 9.7](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/13.0_pp_282_325_Primitive_characters_and_Gauss_sums.pdf#page=6)给出 $`\tau(\overline\xi)\xi(x/v)`$，且 $`|\tau(\overline\xi)|^2=d`$。这里无需假设 $`(d,r)=1`$。

## 3. 对整张表取短区间平方和

令 $`X_*=2H_*^{26}`$，覆盖所有 $`[-X,X]`$。设 $`\eta_1=1`$，$`v>1`$ 时令 $`\eta_v=\min(1,s\log v/H)`$。一致地有

```math
 \sum_{\xi\in\mathcal E_n}\int_{-X_*}^{X_*}
 |F_{a,m,v}(\xi,t)|^2dt \ll h^2\eta_v^2.
 \qquad (4)
```

注意即使 $`s`$ 达到 033 的上端，仍有 $`s=o(h)`$。取

```math
 z=\exp(H/(1000h)),\qquad
 w_p=1-p^{-s/H},\qquad
 M_v(y)=\prod_{p\le z,\ p\mid y,\ p\ne p_0} w_p.
```

当 $`v>1`$ 时 $`p_0`$ 取 $`v`$ 的任一素因子，$`v=1`$ 时不排除素数。每个标记素数 $`p>m^\alpha`$ 都大于 $`v`$ 和 $`z`$，故 $`v`$ 及 $`y`$ 的所有小素因子都由余因子承担。由 032 第 4 节的乘积式，

```math
 |A_{a,m}(vy)|\le \alpha^{-1}\eta_v M_v(y).
 \qquad (5)
```

在 $`v>1`$ 时单独用了 $`w_{p_0}\le\eta_v`$。即使 $`p_0\mid y`$ 也只用一次。

写 $`Y=m/v`$、$`L=Y/(2X_*)`$。任取长 $`L`$ 的实区间 $`I`$，对其中整数有

```math
 \sum_{y\in I} M_v(y)\ll Lh/H,\qquad
 \sum_{y\in I} M_v(y)\left|\sum_{\xi\in\mathcal E_n}b_\xi\xi(y)\right|^2
 \ll \frac{Lh}H\sum_\xi |b_\xi|^2.
 \qquad (6)
```

给出证明。将 $`M_v`$ 按素数写成 $`\prod(1-(1-w_p)\mathbf1_{p\mid y})`$，展开到不超过 $`100h`$ 的最大偶数阶 $`J`$ 即得非负上界。这是容斥的偶阶上界，也可对各素数以概率 $`1-w_p`$ 独立选入后取期望。所得上界为 $`\sum_{l\mid y}c_l`$，$`l\le z^J\le m^{1/10}`$ 且 $`|c_l|\le1`$。

它的密度 $`\sum c_l/l`$ 不超过完整乘积加上 $`\sum_{i>J}(2h)^i/i!\ll H^{-100}`$，这里 $`\sum_{p\le z}1/p\le 2h`$。由素数的 Mertens 估计，完整乘积满足

```math
 \prod_{p\le z,\ p\ne p_0}(1-(1-w_p)/p)
 \ll\frac1{\log z}\exp\left(\sum_{p\le z}\frac{w_p}{p}\right)
 \ll \frac hH.
```

因为 $`\sum w_p/p\ll s\log z/H`$，排除一素数的代价至多为 2。取整误差 $`O(m^{1/10})`$ 可吸收。这证明第一式，也控制第二式展开后的对角项，因为使用了非负上界。

非对角项中，两个不同本原特征之商在公倍模数上非主。对 $`l\mid y`$ 写 $`y=lj`$，若 $`l`$ 与其中一个导子不互素，项恒为零。否则 $`j`$ 上每个完整周期之和为零，余项至多为两个导子的乘积 $`\le(2n)^{2/300}`$。故全部非对角误差

```math
 \ll m^{1/10}(2n)^{2/300}|\mathcal E_n|\sum_\xi |b_\xi|^2
 =o(Lh/H)\sum_\xi |b_\xi|^2
```

可由 036 的表长界吸收。容斥截断在此处用于整个模平方，单独的交叉项不具备这个单侧比较。

由 (6) 对偶，令矩阵元素为 $`\sqrt{M_v(y)}\xi(y)`$，向量为 $`A_{a,m}(vy)/\sqrt{M_v(y)}`$，分母为零处取零。由 (5) 和 (6) 第一式，

```math
 \sum_{\xi\in\mathcal E_n}\left|\sum_{y\in I} A_{a,m}(vy)\xi(y)\right|^2
 \ll \eta_v^2 (Lh/H)^2 .
```

最后令 $`I`$ 在实线上滑动，短区间和只在长 $`O(Y)`$ 的范围内非零。区间指示的傅里叶变换在 $`|t/Y|\le X_*/Y`$ 时模长 $`\gg L`$，故由 Plancherel，(4) 左边至多为

```math
 \ll (H/Y)^2\,Y L^{-2}\cdot Y\eta_v^2 (Lh/H)^2 .
```

这就是 (4)。

## 4. 所有诱导模数的总能量

记 $`\|\cdot\|_2`$ 为 $`[-X_*,X_*]`$ 上的范数。对投影族用以下能量

```math
 \mathcal N_m(D)^2=
 \sum_{X< k\le Q,\ n_k< X}\varphi(k)
 \sum_{\chi\ {\rm induced\ from}\ \mathcal E_n}\|D_{a,k,\chi}\|_2^2 .
```

分子 Parseval 表明，任取两端的投影族，其在 036 第二项中的配对模长不超过两个范数的乘积。

若 $`k=dr`$，则 $`n_r=r/(r,m)\mid n_k`$。由 $`k/\varphi(k)\ll h`$ 有 $`d/\varphi(k)\ll h/r`$。对 (3) 中 $`v>1`$ 的和先用 Cauchy，再将求和次序改成先固定 $`r,v`$，对全部 $`\xi`$ 用 (4)。这部分的能量至多为

```math
 \ll h^3 \sum_{r\le Q,\ n_r< X}\frac{\tau(r)}r
 \sum_{v\mid r,\ v>1}\eta_v^2
 \ll \frac{h^3 s^2}{H^2}\sum_{r\le Q,\ n_r< X}
 \frac{\tau(r)^2(1+\log r)^2}{r}
 =H^{-2+o(1)}.
```

最后用 036 第 5 节的乘积估计，将对数平方吸收到 $`O(h^2r^{1/h})`$。对于 $`v=1`$ 使用更直接的界

```math
 \sum_{r\le Q,\ n_r< X}\frac1r
 \le \sum_{g\mid m}\frac1g\sum_{j\le X}\frac1j\ll h^2.
 \qquad (7)
```

第一因子由 [003](003-energy.md) 的乘积估计给出。故 $`v=1`$ 的能量至多 $`O(h^5)`$。

还要核实 $`F_{a,m}`$ 换成 $`F_{a,n}`$ 的代价。对表内所有特征和 $`|t|\le X_*`$ 一致有

```math
 F_{a,m}(\xi,t)=F_{a,n}(\xi,t)+O(n^{-1/200}).
 \qquad (8)
```

由于 $`|m-n|\le\sqrt n`$，归一化因子相对变化 $`O(n^{-1/2})`$，相位变化 $`O(X_*n^{-1/2})`$。乘积上限改变至多 $`O(\sqrt n)`$ 个整数，每个的重数有界。对 $`p`$ 或 $`u`$ 的每个端点 $`n^\beta`$，改变的整数个数 $`O(1+n^{\beta-1/2})`$，每个整数可配 $`O(n^{1-\beta})`$ 次，且 $`\beta\ge\alpha`$。最后 $`s/H`$ 改为 $`s/H_*`$ 时，$`W(u)`$ 的变化至多

```math
 \ll \frac{s}{\sqrt n H^2}\sum_{j\mid u}\log j
 \ll \frac{s\tau(u)}{\sqrt n H}.
```

由约数函数的次幂界，这些项合计符合 (8)。利用 (7) 和表长界，(8) 的误差对能量的影响也有固定幂次节省。

因此 (3) 与 (1) 的差在 $`\mathcal N_m`$ 下至多为 $`H^{-1+o(1)}`$。另一端代价 $`O(h^{5/2})`$，这证明第 1 节的单个和数替换界。

## 5. 奇数部分多大时两个移位必须隔得远

给本原特征分配固定能量 $`E_a(\xi)=\|F_{a,n}(\xi,\cdot)\|_2^2`$。由 (4) 其和为 $`O(h_*^2)`$。若只保留任意一族 $`\mathcal C\subset\mathcal E_n`$，用 (7) 并保留 $`d/(d,m)\mid n_k`$，则 (1) 中这族的能量至多为

```math
 \ll h_*^3\sum_{\xi\in\mathcal C}
 E_a(\xi)\mathbf1_{d/(d,m)< X}.
 \qquad (9)
```

现在取满足 (2) 的一族。若 $`m_1=n+\sigma 2^i`$ 和 $`m_2=n+\sigma 2^j`$ 是同一符号下对同一导子有贡献的两次移位，$`i< j`$，令 $`u=d/(d,m_1)`$、$`v=d/(d,m_2)`$。则 $`u,v\le X_*`$ 且 $`d\mid um_1,\ d\mid vm_2`$。相减得

```math
 d_{\rm odd}\mid uv(2^{j-i}-1),\qquad
 d_{\rm odd}\le X_*^2 2^{j-i}.
```

因 $`\log X_*=O(h_*)`$，两个指数至少相隔 $`\gg h_*^B`$。分别数两个符号，移位总数为 $`2L_n\asymp H_*`$，每个固定导子出现的比例至多 $`O_B(h_*^{-B})`$。把 (9) 对移位平均再交换求和，得到 $`O_B(h_*^{5-B})`$。另一侧全部投影的平均能量至多 $`O(h_*^5)`$。在移位上用 Cauchy，且 $`m/n\le2`$，删去任一侧的代价为 $`O_B(h_*^{5-B/2})`$，足以给出第 1 节的界。换成 $`H_*^\gamma`$ 时只需作同样的间距计数。

若直接对所有导子分别估出现次数再相加，就要付出表长。在这里，(8) 使不同移位共用同一组 $`E_a(\xi)`$，(4) 才能在计数之后使用。

## 6. 核验范围

[ArcLift.lean](../lean/ArcLift.lean) 用 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，限标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ArcLift.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ArcLift.dual | 有限复矩阵的二次范数对偶，从 (6) 的对偶界回到原序列 |
| BOC.ArcLift.gap | 奇数同时整除两倍数时，消去差中的二次幂后所得的上界 |
| BOC.ArcLift.sparse | 每列出现次数受限时对固定非负能量求和 |

解析估计、筛权和整条归约尚未形式化。下一步检验当奇数部分很小时，表内的素数偏差能否由含高次 2 幂的模数上的零点估计排除。另须考虑可能的实特征例外。中心及弧外仍有缺口，原题未证。
