# 016 · 越过平方根的分布和两个偶数层的相关

2026-12-14 · [题面](../README.md) · [前一篇](015-endpoint.md) · [Lean](../lean/Paired.lean)

沿用 [014](014-parity.md) 的三个权，$`\Omega`$ 按重数计素因子，$`u_+=\max(u,0)`$。

```math
P(x)=\mathbf1_{x\ {\rm prime}}\log x,\quad
W(x)=\mu^2(x)\sum_{d\mid x}\mu(d)(\log x-2\log d)_+,\quad
E(x)=W(x)-P(x).
```

由互补除数配对，$`E`$ 只支撑在平方自由、$`\Omega(x)`$ 为正偶数的合数上，可取负值。下文是纸面证明。带符号的和先按整数计算，卷积为正整数上的加法卷积。

## 1. 结果

写 $`H=\log m`$。对任意固定 $`A,C>0`$，充分大的整数 $`m`$ 和任意区间 $`I\subset (0,m)`$，有

```math
\boxed{
\sum_{q\le m^{0.52}}\tau(q)^C
\left|\sum_{\substack{x\in I\\x\equiv m\bmod q}}W(x)
 -\frac{2|I|\mathbf1_{(m,q)=1}}{\varphi(q)}\right|
\ll_{A,C} m H^{-A}.}
\qquad (1)
```

这里 $`|I|`$ 指长度。余类固定为 $`m`$，所有模数使用同一区间。此结论对 $`W`$ 成立，不能据此把素数分布的水平提高到 $`0.52`$。

对充分大的偶数 $`m`$，记 $`\mathfrak S(m)`$ 为 [013](013-layers.md) 的完整奇异级数，$`R=(P*P)(m)`$，这里暂不截去小素数。则

```math
(W*W)(m)=4m\mathfrak S(m)+O_A(m H^{-A}),\qquad
(P*W)(m)=2m\mathfrak S(m)+O(m H^{-0.08}).
\qquad (2)
```

特别地，

```math
\boxed{\begin{aligned}
(E*E)(m)&=R+O(m H^{-0.08}),\\[3pt]
((E-P)*(E-P))(m)&=4(R-m\mathfrak S(m))+O(m H^{-0.08}).
\end{aligned}}
\qquad (3)
```

第一行的两个卷积支撑完全不同。误差在每个和数上都是绝对误差，不随 $`\mathfrak S(m)`$ 增大。

## 2. 两列任意除数系数的取整误差

受[讨论 5351](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5351) 中用 Kloosterman 分数处理大除数的思路启发，这里直接估计区间计数的两个取整误差。记 $`[d,q]`$ 为最小公倍数。对任意两列实数 $`|a_d|\le\tau(d)^C`$、$`|b_q|\le\tau(q)^C`$，支撑在 $`d\le m^{0.5001}`$、$`q\le m^{0.52}`$，有

```math
\sum_{d,q}a_db_q
\left(\#\{x\in I:d\mid x,\ q\mid m-x\}
-\frac{|I|\mathbf1_{(d,q)\mid m}}{[d,q]}\right)
\ll_C m^{1-1/10000}.
\qquad (4)
```

可先用左开右闭区间，在 $`m`$ 处取左极限以排除 $`x=m`$。改动内部整数端点损失 $`m^{o(1)}`$，因为两端都为正整数，且除数函数的固定次幂为 $`m^{o(1)}`$。也可让两端点从区间内或外取极限。

设 $`g=(d,q)`$。必须 $`g\mid m`$。令 $`d=gu`$、$`q=gv`$，$`(u,v)=1`$，则 $`x=gu j`$，$`j\equiv(m/g)\bar u\bmod v`$。这里 $`\bar u`$ 是模 $`v`$ 的逆元。区间端点 $`T`$ 引出的取整式是

```math
\left\lfloor t_{uv}(T)\right\rfloor,\qquad
t_{uv}(T)=\frac{T}{g u v}-\frac{m}{g}\frac{\bar u}{v}.
```

两端相减，线性部分恰给出 (4) 中的主项。把 $`u,v`$ 分到二进块 $`u\asymp U,v\asymp V`$，范围按需要截短。取 $`\eta=1/5000`$。当 $`UV\le m^{1-\eta}`$，每对误差至多 1，平凡界足够。这也涵盖 $`v=1`$。

其余块分离两列系数的正负部分，设 $`c_{uv}\ge0`$ 为相应乘积乘以互素条件。用 [Erdős–Turán 不等式 (4.2)](https://arxiv.org/pdf/0809.4049#page=9)，记 $`e(t)=\exp(2\pi i t)`$，有

```math
\left|\sum_{u,v}c_{uv}\left(\{t_{uv}(T)\}-\frac12\right)\right|
\ll \frac{UV m^{o(1)}}{J}
+\sum_{j=1}^J\frac1j\left|\sum_{u,v}c_{uv}e(j t_{uv}(T))\right|.
```

这是将半开区间的偏差积分。非负整数权可重复点，有理权缩放，实权取极限。这样即使相位为整数，取整约定也保持不变。取 $`J=\lceil UV m^{-1+\eta}\rceil`$，则 $`jm/(gUV)\ll m^\eta`$。

对每个 $`j`$，先拿掉相位中的 $`jT/(guv)`$，由 [Bettin–Chandee 定理 1](https://arxiv.org/pdf/1502.00769#page=2) 取第三变量仅为 1，参数 $`-jm/g\ne0`$，任意子矩形的和一致地

```math
\ll_\varepsilon m^{\eta/2+\varepsilon}
\left((UV)^{1/2+7/20}(U+V)^{1/4}
 +(UV)^{1/2+3/8}(U+V)^{1/8}\right).
```

两列的范数积为 $`O((UV)^{1/2}m^{o(1)})`$，已吸收在式内。二维分部求和恢复光滑因子，代价 $`\ll(1+jm/(gUV))^2\ll m^{2\eta}`$，这由两个一次偏导和混合偏导的积分得到。于是两项的指数分别至多

```math
1.0201\cdot0.85+0.52/4+5\eta/2,\qquad
1.0201\cdot0.875+0.52/8+5\eta/2
```

再加任意小量。两个数都小于 $`0.999`$。而 $`UV/J\le m^{1-\eta}`$。合并频率、各块和 $`g\mid m`$，只损失 $`m^{o(1)}`$，即得 (4)。

## 3. 两个短和的主项

对 $`k\le m^2`$、$`m^{1/5}\le X\le T\le m`$，一致有

```math
\begin{aligned}
\sum_{\substack{b\le X\\(b,k)=1}}\frac{\mu(b)}b\log(T/b)
 &=\frac{k}{\varphi(k)}+O_N(H^{-N}),\\[3pt]
\sum_{\substack{b\le X\\(b,k)=1}}\frac{\mu(b)}{\varphi(b)}\log(T/b)
 &=\mathfrak S(k)+O_N(H^{-N}).
\end{aligned}
\qquad (5)
```

这里 $`N`$ 任意固定，奇数 $`k`$ 时定义 $`\mathfrak S(k)=0`$。先看基础系数 $`\mu(b)/b`$，不加互素限制。由[莫比乌斯部分和界](https://arxiv.org/abs/2208.06141)和分部求和，截去 $`b>X`$ 只损失任意对数负幂，$`X\ge m^{1/10}`$ 即可。完整和为 1，因为 $`1/\zeta(1+s)`$ 在零点的值为 0，导数为 1，两个级数均可从 $`s>0`$ 取极限。

对 (5) 两行，分别将实际系数写成基础系数与 $`c(l)`$ 的狄利克雷卷积。用变量 $`z=p^{-s}`$ 记 $`c`$ 的局部生成函数。在 $`p\mid k`$ 两行均为 $`(1-z/p)^{-1}`$，在 $`p\nmid k`$ 分别为

```math
1,\qquad \frac{1-z/(p-1)}{1-z/p}.
```

取 $`\rho=1/\log H`$，有 $`\sum_l |c(l)|l^\rho\ll H^{O(1)}`$。确实，后一分式的非常数部分绝对和在 $`z=p^\rho`$ 处为 $`O(p^{-2+\rho})`$。对 $`p\mid k`$，在 $`p\le H^2`$ 用 $`p^\rho\le e^2`$，更大的素因子至多有 $`O(H)`$ 个。于是 $`l>\sqrt X`$ 的代价为 $`O_N(H^{-N})`$，基础和即使用 $`O(H^2)`$ 也足够。其余用 $`X/l,T/l`$ 代入基础和，主项为 $`\sum_l c(l)`$。在各局部因子取 $`z=1`$，得到 (5)。

## 4. 证明分布式，包含非单位类

令 $`W_D`$ 表示 $`W`$ 中只留 $`d\le D`$ 的权。实际将证明 (1) 中的 $`W`$ 可以换成任意 $`m^{0.4}\le D\le\sqrt m`$ 的 $`W_D`$。取 $`D=\sqrt m`$ 即为原式。

按每个内和与主项之差的符号，选取 $`|b_q|\le\tau(q)^C`$。只需估计带 $`b_q`$ 的有符号和。可以限于 $`x\ge m^{0.8}`$，因为每个整数 $`m-x>0`$ 的除数权之和为 $`m^{o(1)}`$，主项在小区间上的代价也只有 $`m^{0.8}H^{O_C(1)}`$。

将 $`\mu^2(x)=\sum_{r^2\mid x}\mu(r)`$ 截到 $`r\le H^K`$，$`K`$ 充分大。可能有差异的整数共 $`O(m H^{-K})`$ 个，权之积由 $`H`$ 乘两端除数函数的固定次幂控制，用 Cauchy 和固定阶除数矩即得所需误差。把正部写成

```math
(\log x-2\log d)_+=2\int_0^{H/2}
\mathbf1_{d\le e^t}\mathbf1_{x\ge e^{2t}}\,dt .
```

每个 $`t`$ 上按 $`[r^2,d]`$ 合并系数，其绝对值至多为相应除数函数的平方，模数不超过 $`H^{2K}\sqrt m\le m^{0.5001}`$。由 (4) 换成连续主项，积分后误差仍足够小。换回积分次序，在每个实数 $`x\in I`$、$`x\ge m^{0.8}`$ 处，需要计算的密度为

```math
2\sum_{q} b_q\sum_{r\le H^K}\mu(r)
\sum_{d\le X}\frac{\mu(d)\mathbf1_{([r^2,d],q)\mid m}}
 {[r^2,d,q]}\log(T/d),\qquad T=\sqrt x,\quad X=\min(D,T).
\qquad (6)
```

### 4.1 哪些小因子可以自由选择

固定 $`q,r`$，令 $`k=[r^2,q]`$。若 $`(r^2,q)\nmid m`$ 则贡献为零。否则写平方自由的 $`d=h b`$，其中 $`h=(d,k)`$、$`(b,k)=1`$。此时 $`[r^2,d,q]=kb`$。记 $`\mathcal P`$ 为所有整除 $`r`$ 或 $`(q,m)`$ 的素数。相容条件恰好允许 $`h`$ 取 $`\mathcal P`$ 任意子集的乘积。逐素数检查如下。

- 在 $`p\mid r`$ 处，$`d`$ 对最小公倍数 $`[r^2,d]`$ 的该素数次数没有影响。
- 在 $`p\mid q`$、$`p\nmid r`$ 处，若选入 $`p`$，只要求 $`p\mid m`$。
- 其他素数不能出现在 $`h`$ 中。

对 $`h\le m^{0.1}`$，用 (5) 第一行，参数为 $`X/h,T/h,k`$。在 (6) 内去掉系数 $`2b_q\mu(r)`$ 后，每个 $`h`$ 的贡献为

```math
\frac{\mu(h)}{\varphi(k)}+O_N(H^{-N}/k).
```

误差可求和。每对 $`r,q`$ 的 $`h`$ 个数至多为 $`\tau(r)\tau(q)`$，且 $`k\ge q`$，故只损失固定对数幂。

### 4.2 为什么可以补齐所有子集

若 $`h>m^{0.1}`$，令 $`j=h/(h,r)`$，则 $`j\mid m`$、$`j\mid q`$、$`j>m^{0.1}/H^K`$。原项和补入的主项绝对值均为 $`O(H^2/q)`$，这是用调和和与 $`k/\varphi(k)\ll H`$ 得到的。固定 $`r,j`$ 至多有 $`\tau(r)`$ 个 $`h`$。利用

```math
\sum_{j\mid m,\ j>m^{0.1}/H^K}
\sum_{\substack{q\le m^{0.52}\\j\mid q}}
\frac{\tau(q)^C}{q}
\le m^{o(1)}\sum_{j\mid m,\ j>m^{0.1}/H^K}\frac1j
\le m^{-0.1+o(1)}
```

可知即使加总所有 $`r`$ 也可忽略。这里保留 $`j\mid m`$ 很重要。

现在对 $`\mathcal P`$ 的所有子集求符号和，只在 $`\mathcal P`$ 为空时保留，即 $`r=1`$ 且 $`(q,m)=1`$。此时 $`k=q`$。这证明 (6) 为 $`2\sum_{(q,m)=1} b_q/\varphi(q)+O_A(H^{-A})`$，积分即得 (1)。因此 $`W-W_D`$ 在 (1) 的整个模数范围内具有零主项。

## 5. 两种配对

对 $`F=W`$ 或 $`P`$，令 $`c_W=2,c_P=1`$。取 $`F=W`$ 时令 $`D=\sqrt m`$，取 $`F=P`$ 时令 $`D=\sqrt m/H^B`$，$`B`$ 足够大。现在计算 $`F*W_D`$。

同第 4 节截去 $`y<m^{0.8}`$，展开 $`W_D(y)`$ 中的平方自由条件到 $`r\le H^K`$，把正部写成积分。先固定 $`K`$ 使截断误差足够小。对每个 $`t`$ 按 $`q=[r^2,d]`$ 分组后，另一端 $`x=m-y`$ 满足 $`x\equiv m\bmod q`$。区间由 $`y\ge e^{2t}`$ 等条件决定，与 $`q`$ 无关。

- 对 $`W`$ 用 (1)。模数至多为 $`\sqrt m H^{2K}`$。
- 对 $`P`$ 用[经典 Bombieri–Vinogradov 定理 20.6](https://mathdept.byu.edu/~nick/ucla/205a/205a-notes.pdf)，最后取 $`B`$ 使 $`\sqrt m H^{2K-B}`$ 在容许范围内。素数幂的更换代价为 $`m^{1/2+o(1)}`$，因为每个素数幂只涉及 $`m-x`$ 的除数。非单位类中，素数 $`x`$ 必整除 $`m`$，同理可略。单位类上无权的绝对误差和可乘任意固定除数幂，方法是将 Cauchy 用在无权误差和与双倍幂误差和上。后一项用每个模数 $`O(mH^2/q)`$ 的平凡界，总计 $`m H^{O(1)}`$。

这两种运算都可令误差小于 $`O_A(m H^{-A})`$，包括对 $`t`$ 的积分。连续主项在每个 $`m^{0.8}\le y\le m`$ 处的密度为

```math
2c_F\sum_{\substack{r\le H^K\\(r,m)=1}}\frac{\mu(r)}{\varphi(r^2)}
\sum_{h\mid r}\mu(h)
\sum_{\substack{b\le X/h\\(b,mr)=1}}\frac{\mu(b)}{\varphi(b)}
   \log\frac{T}{hb},\qquad T=\sqrt y,\quad X=\min(T,D).
```

这里 $`d=h b`$，$`h=(d,r)`$，只需要平方自由的 $`r`$。因为 $`[r^2,d]=r^2b`$，分母恰可拆开。由 (5) 第二行，内和为 $`\mathfrak S(mr)+O_N(H^{-N})`$，主项与 $`h`$ 无关。故只有 $`r=1`$ 保留主项。积分后得

```math
(F*W_D)(m)=2c_F m\mathfrak S(m)+O_A(mH^{-A}).
```

对 $`P`$ 还需补回 $`P*(W-W_D)`$，由 [015 式 (2)](015-endpoint.md) 知其绝对值为 $`O_B(mH^{-0.08})`$。此处只需选一次固定精度，例如 $`A=2`$。至此证明了 (2)。最后利用 $`E=W-P`$ 和卷积交换律，直接展开得到 (3)。

## 6. 留下的缺口

若回到原题的素数范围，$`|m-n|\le\sqrt n`$ 时被删的有序对至多 $`O(\sqrt n)`$ 个，加权后仍为 $`o(n)`$。由 [003 第 2 节](003-energy.md) 的配对估计，将对数权换成统一权重的代价也为 $`o(n)`$。再用 $`\mathfrak S(m)\ll\log\log m`$ 及 (3)，可见下式与 [004 第 5 节](004-truncation.md) 中的量一致相差 $`o(n)`$，故其充分条件也可使用

```math
D(m)=(E*E)(m)-m\mathfrak S(m).
```

还需给 $`D(n)-A D`$ 一个带固定余量的逐偶数下界，其中 $`A`$ 在此表示二次幂的双向移位平均。仅从 (3) 得到 $`(E*E)(m)\ge-o(m)`$ 远远不够。即使忽略 $`E`$ 的负值，非负性本身也不能给出所需主项。

## 7. 核验范围

[Paired.lean](../lean/Paired.lean) 在 Lean 4.36.0、同 009 的 Mathlib 下严格通过，公理仅用标准三公理的子集。可运行

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Paired.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.Paired.modulus | 第 4 节互素变量与固定模数的最大公因子、最小公倍数 |
| BOC.Paired.vanish | 非空素数集合的全部子集符号和 |
| BOC.Paired.budget | 第 2 节最坏情形下的两项指数余量 |
| BOC.Paired.transfer | 从 (2) 到 (3) 的两个误差恒等式 |

取整和的估计、分布定理、局部密度及渐近求和仍为纸面推导，原命题尚未证明。
