# 028 · 指定短除数后的消去与最小素因子

2026-12-14 · [题面](../README.md) · [前一篇](027-marked-series.md) · [Lean](../lean/DivisorTest.lean)

[025](025-two-marks.md) 在 $`d\mid x`$ 上使用短除数和。现在另给 $`x`$ 本身指定一个短除数 $`t`$。它可以与莫比乌斯变量 $`a=x/d`$ 有公因子。把这个公因子单独提出后，密度主项中出现 $`\sum_{g\mid t}\mu(g)`$。这允许我们在真实整数上对小素因子做带符号的容斥。

## 1. 短除数检验

沿用 [026](026-box-average.md) 的全部记号。特别地，$`m`$ 为充分大偶数，$`H=\log m,\ h=\log H`$。两标记阈值为 $`\alpha,\beta>0`$。写

```math
B_\kappa(x,y)=
\sum_{\substack{p\mid x,\ q\mid y\\p>m^\alpha,\ q>m^\beta\\x/p>1,\ y/q>1}}
\frac{\log p\log q}{H^2}
\sum_{\substack{w\mid xy/(pq)\\pqw\le m^\kappa}}\mu\left(\frac{xy}{pqw}\right),
\qquad B=\mathbb E_\kappa B_\kappa .
```

标记 $`p,q`$ 只取素数。对固定 $`\gamma,\delta\ge0`$，要求

```math
\alpha+\beta+\gamma+\delta<\kappa_0-37/38,\qquad
\kappa_0\le\kappa\le\kappa_1<1.
```

取两列任意实系数 $`C_t,E_s`$，分别支撑于 $`t\le m^\gamma, s\le m^\delta`$，绝对值由 $`H`$ 和对应约数函数的固定次幂控制。设

```math
U_C(x)=\sum_{t\mid x} C_t,\qquad V_E(y)=\sum_{s\mid y} E_s .
```

对任意区间 $`I\subset(0,m)`$、任意固定 $`A>0`$，以下是纸面结论，误差对允许的两列系数和 $`\kappa`$ 一致。

```math
\boxed{\begin{aligned}
H^2\sum_{\substack{x+y=m,\ x\in I\\(x,y)=1}}
U_C(x)V_E(y) B_\kappa(x,y)
&=C_1 E_1\big(R_I(m)-|I|\mathfrak S(m)\big)\\[3pt]
&\quad+O_A(m H^{-A}).
\end{aligned}}
\qquad (1)
```

所以换成 $`B`$ 也成立。例如只选左端的符号，右端取常数 1，就得

```math
H^2\sum_{1< t\le m^\gamma}
\left|\sum_{\substack{x+y=m,\ x\in I\\(x,y)=1,\ t\mid x}} B_\kappa(x,y)\right|
\ll_A m H^{-A}.
\qquad (2)
```

这里可以对 $`t`$ 取绝对值。两端一起加权时需要两列分离，尚未证明对任意二维系数成立。

## 2. 合并模数时先分出公因子

在 025 第 2 节的 $`\mathcal B(f,g)`$ 中插入 $`U_C(x)V_E(y)`$。把 $`x=ad,\ y=be`$ 上的权分别取为对数或短除数和，短除数指标为 $`k\le m^\alpha,\ l\le m^\beta`$。对数端把相应指标固定为 1，额外保留对数。下文证明 025 式 (2) 的四项主项都乘 $`C_1 E_1`$。

无乘积截点时，由 $`\mu\star\log=\Lambda`$ 及 $`\mu\star(\mathbf1\star A)=A`$，有短除数和的一侧仅支撑在短端点。对数一侧若为素数且超过相应短除数范围，就只剩 $`C_1`$ 或 $`E_1`$。高次幂、短端点和不互素素数对均有幂次节省，即使乘入每点 $`m^{o(1)}`$ 的权。故只需处理 $`de>m^\kappa`$。如 024 第 3 节可限 $`x,y\ge m/H^K`$，所用固定约数矩的次数相应增大。

记 $`[i,j]`$ 为最小公倍数。左侧在 $`\mu(a)\ne0`$ 时写

```math
g=(a,t),\qquad a=g u,\qquad (u,t)=1,\qquad
j=[k,t/g],\qquad D=[ak,t]=a j.
\qquad (3)
```

事实上 $`a`$ 平方自由，故除去 $`g`$ 后 $`u`$ 与 $`t`$ 互素。反过来 $`g\mid t,\ (u,t)=1`$ 保证 $`(gu,t)=g`$。于是 $`t\mid x`$ 与 $`k\mid d`$ 合起来等价于 $`j\mid d`$。不需要 $`k,t`$ 互素。右侧同理得到 $`Q=[bl,s]`$。固定 $`D`$ 时 $`a,k,t`$ 都整除它，合并到 $`D`$ 的重数和系数只损失 $`\tau(D),H`$ 的固定次幂。特别是对任一固定 $`J`$，

```math
\sum_{D\le m}\frac{1}{D}
\sum_{[ak,t]=D}\big(\tau(a)\tau(k)\tau(t)\big)^J
\le\sum_{D\le m}\frac{\tau(D)^{3J+3}}D
\ll_J H^{O_J(1)}.
\qquad (4)
```

取 $`0<\epsilon<1/100`$ 充分小，使 $`\kappa'=\kappa_0-\alpha-\beta-\gamma-\delta-2\epsilon>37/38`$。置 $`U=m^{1/2-\epsilon}`$。

## 3. 两个模数都小的主项

若 $`D,Q\le U`$，则 $`de>m^\kappa`$ 自动成立。按 [024 第 3 节](024-collapse.md) 在 $`(DQ,m)=(D,Q)=1`$ 时密度为 $`\varphi(m)/(mDQ)`$，其他情形密度为零。取整和分部求和的总代价为 $`U^2m^{o(1)}`$。由 (4) 可在主项中恢复积分长度。

固定 $`Q,t,k,g`$。令 $`L=g[k,t/g]`$，则 $`D=Lu`$，$`L\le kt`$。若 $`(L,Qm)>1`$ 就无贡献。否则内变量满足

```math
u\le U/L,\qquad (u,tQm)=1,\qquad \mu(a)=\mu(g)\mu(u).
```

这里 $`U/L\ge m^{1/5}`$ 且 $`tQm\le m^2`$。若左侧用短除数和，直接按 024 第 3 节的零次矩，$`\sum\mu(u)/u\ll_N H^{-N}`$，其中 $`N`$ 可任取。外面的 $`1/(LQ)`$ 求和只损失对数幂，因为 $`k,t\mid L,\ g\mid t`$。右侧用短除数和时对称处理。

剩下两个对数。若 $`t>1`$，此时 $`k=1`$，所以 $`L=t`$ 与 $`g`$ 无关。固定 $`u`$ 先求 $`g`$ 得到

```math
\sum_{g\mid t}\mu(g)\mu(u)(\log x-\log g-\log u)=\mu(u)\Lambda(t).
\qquad (5)
```

随后仍可用零次矩。$`s>1`$ 同理。最后 $`t=s=1`$ 的贡献由 024 给出 $`C_1 E_1 |I|\mathfrak S(m)`$，有任意对数精度。

## 4. 两个模数都大或只有一个大

### 两个都大

先加 $`(DQ,m)=1`$，再对 $`(x,m)=1`$ 展开容斥，记指标为 $`c\mid m`$。$`c>m^\epsilon`$ 的倍数点仍只有 $`O(m^{1-\epsilon+o(1)})`$ 的代价。其余按 $`a,b`$ 分公比 $`1+\rho`$ 的格，$`\rho=H^{-F}`$。在可能有贡献的格上 $`ab\ll m^{2-\kappa_0}`$，故

```math
cDQ\ll m^{2-\kappa_0+\alpha+\beta+\gamma+\delta+\epsilon},
\qquad \max(cD,Q)\ll m^{3/2-\kappa'} .
```

第二式用 $`D,Q>U`$。每格按 $`cD,Q`$ 分别合并，固定 $`c`$ 且 $`(D,m)=1`$，相容时密度为 $`1/(c D Q)`$。在二进区间上应用 [023 式 (6)](023-hyperbola.md) 和其中的 [Bettin–Chandee 定理 1](https://arxiv.org/pdf/1502.00769#page=2)。分离系数允许带上各自的 $`\log a,\log b`$。用正系数处理 $`xy=m^\kappa ab`$ 边界，涉及总长 $`O(m\sqrt\rho)`$ 的区间，主项损失由 (4) 和 $`\sum_{c\mid m}1/c\ll H`$ 控制为 $`m\sqrt\rho`$ 乘固定对数幂，取整误差有幂次节省。取 $`F`$ 足够大后恢复精确截点。

在密度中固定实位置 $`x`$ 及 $`b,Q,c,k,t,g`$ 等，仍有 $`D=Lu`$。此时 $`u>U/L\ge m^{1/5}`$，且由 $`Q>U`$ 和乘积限制有 $`u\le D< m^{3/4}`$。允许的 $`u`$ 构成一个区间并要求 $`(u,tQm)=1`$。这里 $`Q\ll m^{3/2-\kappa'}`$，故仍有 $`tQm\le m^2`$。零次矩在可变上限处相减并分部求和，连同可能出现的 $`\log u`$ 一起消去。

### 只有左侧大

设 $`D>U,\ Q\le U`$。交换 $`a`$ 与 $`d=x/a`$ 的角色。(3) 给出三个条件

```math
j\mid d,\qquad x>U(d/j),\qquad dy>m^\kappa b.
```

以相同公比分割 $`d/j,d,b`$，把每格的 $`x`$ 区间换成共用的区间。因为 $`d/j`$ 是 $`x`$ 的整数除数，第一处边界 $`|x-U(d/j)|\ll\rho m`$ 上的不同点数为 $`O(\rho mH+m/U)`$。第二处仍有 $`b\le U,\ d\ll H^K m^{\kappa-1}b`$。故按 [024 第 5 节](024-collapse.md) 对 $`d\mid x,b\mid y`$ 计数，两处合计至多

```math
O\left(\rho mH^3+m/U+H^K m^{\kappa-2\epsilon}+U\right).
```

在换区间前后一直保留 $`g\mid a,(a/g,t)=1`$ 和 $`j\mid d`$。因此 $`t\mid x`$，所有重数可由两端约数函数的固定次幂控制。用 Cauchy 和固定阶约数矩即可。

接下来写 $`\mu(a)=\lambda(x)\lambda(d)\mu^2(x/d)`$。展开 $`(a/g,t)=1`$，得到 $`e'\mid t,\ ge'\mid a`$，系数为 $`\mu(e')`$。再展开 $`r^2\mid a`$ 和 $`c\mid(x,m)`$，按 024 截至 $`r\le H^J,\ c\le m^\epsilon`$。大 $`r`$ 或大 $`c`$ 的代价按其倍数点数和约数矩处理，取 $`J`$ 充分大。左侧合并到

```math
D'=[dge',dr^2,c]\le d\,t^2 H^{2J} m^\epsilon
\ll m^{1/2+2\epsilon+\alpha+3\gamma}H^{2J}.
```

这里 $`d\ll mj/U\le m^{1/2+\epsilon+\alpha+\gamma}`$。更要注意 $`t\mid dg`$，因为 $`t/g\mid j\mid d`$。故 $`t,k,g,e',r,c,d`$ 都整除 $`D'`$。合并系数仍满足约数幂界。右侧独立合并到 $`Q`$。若有对数权，左端保留 $`\log d`$，右端把 $`\log y-\log b`$ 展开后分部求和。实际范围满足 $`D'\le m\exp(-\sqrt H)`$ 和 $`Q\le m^{1/2-\epsilon}`$，所以每格可用 [014 第 2 节](014-parity.md) 的单侧消去定理。另一种排列只需反射区间。

至此四个截断和的主项都乘上了 $`C_1E_1`$。照 025 第 4 节减去两端的短冯·曼戈尔特和，去掉大于标记阈值的高次素数幂。新权在每点至多 $`m^{o(1)}`$，不影响该处的幂次节省。得到 (1)。

## 5. 合用一份除数范围

设 $`0<\xi<\kappa_0-37/38-\alpha-\beta`$。对每个整数 $`1\le R\le H`$，设 $`Z=m^{\xi/R}`$，$`n=\omega(xy)`$。下式用 026 的区间平均 $`B`$。对任意固定 $`0<a<1/2`$ 有

```math
\boxed{\begin{aligned}
H^2\sum_{\substack{x+y=m,\ x\in I,\ (x,y)=1\\n\le R,\ p\mid xy\ \Rightarrow\ p>Z}} B(x,y)
&=R_I(m)-|I|\mathfrak S(m)\\[3pt]
&\quad+O_{a,A}\left(m H^{-A}+
\frac{m\mathfrak S(m)}{((R+1)!)^a}\right).
\end{aligned}}
\qquad (6)
```

$`p`$ 只取素数。证明时对所有不超过 $`Z`$ 且整除 $`xy`$ 的不同素数做容斥，只选至多 $`R`$ 个。因 $`(x,y)=1`$，按左右选择的个数 $`i,j`$ 拆开，每项就是 (1) 中的两列。左列取由 $`i`$ 个不同小素数构成的乘积，系数 $`(-1)^i`$，右列同理。范围指数之和 $`(i+j)\xi/R\le\xi`$。为使 (1) 的常数固定，可把两个指数分别向上取到一个固定的有限网格，步长小于余量的一半。至多 $`(R+1)^2`$ 项，增加 (1) 的对数节省次数即可。只有 $`i=j=0`$ 保留主项。

在 $`n\le R`$ 的点上，容斥完整。其余点上截断权至多 $`2^n`$，直接用 026 式 (2) 的 $`L=2`$ 和阶乘权。这就证明 (6)，也解释了为什么能把指数 $`\xi`$ 在两端合用。

例如固定 $`\epsilon_0>0`$，令

```math
R=\left\lceil (2+\epsilon_0)\frac{\log h}{\log\log h}\right\rceil .
```

选 $`1/(2+\epsilon_0)<a<1/2`$。由 $`\mathfrak S(m)\ll h`$，(6) 的误差为 $`o(m)`$。再要求 $`xy`$ 平方自由只多损失 $`O(H^2 2^R m/Z)=o(m)`$。此时保留的每个素因子都满足 $`(\log p)/H>\xi/R`$，比 026 的 $`h^{-2}`$ 大。**提高下限用到了符号。** 这里没有提高 026 式 (2) 中绝对值权的最小素因子指数。

## 6. 核验与剩余问题

[DivisorTest.lean](../lean/DivisorTest.lean) 用 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/DivisorTest.lean
```

| 定理 | 已核验范围 |
| --- | --- |
| BOC.DivisorTest.select | 平方自由时公因子的唯一选取 |
| BOC.DivisorTest.leftover | 指定短除数后剩下的整除条件 |
| BOC.DivisorTest.modulus | (3) 的最小公倍数公式 |
| BOC.DivisorTest.density | (5) 的有限求和 |
| BOC.DivisorTest.sieve | 截断次数足够时的容斥 |

分区、解析估计与 (1)、(2)、(6) 为纸面结果。它们没有给出中心相对二次幂移位的下界。下一步检验额外的短除数条件在 [027](027-marked-series.md) 的连续模型中是否也自动消失，特别要看条件落在已标记坐标和未标记坐标时有何区别。
