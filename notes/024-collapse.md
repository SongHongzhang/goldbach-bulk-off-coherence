# 024 · 把两个余因子合成一道二次式

2026-12-14 · [题面](../README.md) · [前一篇](023-hyperbola.md) · [Lean](../lean/Collapse.lean)

[023](023-hyperbola.md) 留下两道平方根截点。若沿着每条同余数列直接估计，两端的截点会把一些数列截得很短。回到冯·曼戈尔特函数，用两次零次矩消去，可以同时移除这两道截点。新的和只需知道 $`x(m-x)`$ 和它的一个除数。

## 1. 逐个和数的公式

固定 $`37/38<\kappa<1`$，$`H=\log m`$。设 $`m`$ 是充分大的偶数，$`I\subset(0,m)`$ 是任意区间，$`R_I(m)`$ 是有序素数对 $`p+p'=m`$、$`p\in I`$ 的对数权之和。定义

```math
B_z(m;I)=\sum_{\substack{x\in I\cap\mathbb Z\\ z\mid x(m-x)}}
\mu\left(\frac{x(m-x)}z\right),\qquad
D_t(m;I)=\frac12\sum_{\substack{z\le m^\kappa\\ (z,m)=1}}
(\log z-t)^2 B_z(m;I).
```

对每个固定的 $`A>0`$，一致于 $`I`$ 和 $`|t|\le H`$，有如下纸面结果。

```math
\boxed{D_t(m;I)=R_I(m)-|I|\mathfrak S(m)+O_{\kappa,A}(m H^{-A}).}
\qquad (1)
```

这里 $`|I|`$ 是实长度，$`\mathfrak S`$ 是 [013](013-layers.md) 的完整奇异级数。允许 $`z`$ 含平方因子，也允许它与商有公因子。取 $`t=0`$，系数自动删去 $`z=1`$。分别取 $`t=0,\pm1`$ 相减，还得到

```math
\sum_{\substack{z\le m^\kappa\\ (z,m)=1}}(\log z)^j B_z(m;I)
\ll_{\kappa,A}mH^{-A},\qquad j=0,1 .
\qquad (2)
```

两个低阶矩有任意对数节省。二阶矩正是未知量。这里的误差改进针对 (1) 的新表达式，不改变 [023 式 (2)](023-hyperbola.md) 的误差声明。

## 2. 合并前的恒等式

写 $`x+y=m`$，$`x=ad,\ y=be`$，所有变量为正整数。若 $`x,y>1`$，则

```math
\frac12\sum_{a\mid x,\ b\mid y}\mu(a)\mu(b)
  (\log(de)-t)^2=\Lambda(x)\Lambda(y).
\qquad (3)
```

把平方写为 $`(\log(xy)-t-\log a-\log b)^2`$，只依赖一侧的项在另一侧求和后消掉。余下用 $`\sum_{a\mid x}\mu(a)\log a=-\Lambda(x)`$。若 $`(x,y)=1`$，对 $`z\mid xy`$，唯一的拆法是 $`d=(z,x),\ e=(z,y)`$，且 $`\mu(a)\mu(b)=\mu(xy/z)`$。此时 $`(z,m)=1`$。反过来，若 $`(z,m)=1`$ 而某个素数同时整除 $`x,y`$，它的平方必整除商，莫比乌斯函数为零。

所以对互素数对求 (3)，其中 $`de\le m^\kappa`$ 的部分就是 $`D_t`$，允许补回 $`x=1`$ 或 $`y=1`$ 的 $`m^{o(1)}`$ 误差。冯·曼戈尔特函数中素数的高次幂仅涉及 $`O(\sqrt m H)`$ 个端点，非互素素数对至多一个。只需证明

```math
\frac12\sum_{\substack{x+y=m,\ x\in I\\ (x,m)=1}}
\ \sum_{\substack{ad=x,\ be=y\\ de>m^\kappa}}
\mu(a)\mu(b)(\log(de)-t)^2
=|I|\mathfrak S(m)+O_{\kappa,A}(mH^{-A}).
\qquad (4)
```

以下给出细节。

## 3. 两个余因子都小

取 $`0<\epsilon<1/100`$ 使 $`\kappa-2\epsilon>37/38`$，令 $`U=m^{1/2-\epsilon}`$。先限制 $`x,y\ge m/H^K`$，$`K`$ 足够大。被删的整数点上，绝对权至多 $`O(H^2\tau(x)\tau(y))`$，用 Cauchy 和固定阶约数矩，代价可取为 $`O(mH^{-A})`$。恢复主项长度时也可吸收此误差，因为 $`\mathfrak S(m)\ll\log H`$。

当 $`a,b\le U`$，$`de\ge m^2/(H^{2K}U^2)>m^\kappa`$，截点自动满足。互素要求使 $`(ab,m)=(a,b)=1`$。固定这样的 $`a,b`$ 后，在 $`a\mid x,\ b\mid y`$ 下展开 $`(x,m)=1`$ 为 $`\sum_{c\mid m,\ c\mid x}\mu(c)`$。密度为 $`\varphi(m)/(mab)`$，每对取整至多损失 $`O(\tau(m))`$。平方权的上界与总变差均为 $`O(H^2)`$，故总误差 $`\ll H^2 U^2\tau(m)`$ 有幂次节省。

在固定的实数 $`x`$ 处，设 $`T=\log(xy)-t`$。密度主项为

```math
\frac{\varphi(m)}{2m}
\sum_{\substack{a,b\le U\\ (ab,m)=(a,b)=1}}
\frac{\mu(a)\mu(b)}{ab}(T-\log a-\log b)^2 .
```

[016 式 (5)](016-paired.md) 第一行分别用上参数 $`m,m^{3/4}`$ 后相减，得到对 $`k\le m^2`$ 的一致估计

```math
\sum_{\substack{a\le U\\ (a,k)=1}}\frac{\mu(a)}a
 \begin{pmatrix}1\\ \log a\end{pmatrix}
=\begin{pmatrix}0\\ -k/\varphi(k)\end{pmatrix}
 +O_N(H^{-N}).
```

其中 $`N`$ 任意固定。只依赖一侧的项先在另一侧用零次矩，外层调和和只损失对数幂。混合项先取 $`k=bm`$ 求和，再用 $`(b,m)=1`$，得到

```math
-\sum_{\substack{b\le U\\ (b,m)=1}}\frac{\mu(b)\log b}{\varphi(b)}
=\mathfrak S(m)+O_N(H^{-N})
```

至任意对数精度，最后一步对 016 式 (5) 第二行作同样的两参数运算。积分给出 (4) 的全部主项。

## 4. 两个余因子都大

设 $`a,b>U`$。有

```math
ab< m^{2-\kappa},\qquad
\max(a,b)< m^{3/2-\kappa+\epsilon}.
```

仍可先加 $`(ab,m)=1`$，然后展开 $`c\mid (x,m)`$ 的容斥。对 $`c>m^\epsilon`$，只数 $`x`$ 的倍数，所有除数权和 $`\tau(m)`$ 合计损失 $`m^{o(1)}`$，总代价 $`\ll m^{1-\epsilon+o(1)}`$。

对 $`c\le m^\epsilon`$，实际的两个模数为 $`ca,b`$，可用 [023 式 (6)](023-hyperbola.md) 的参数 $`\kappa-2\epsilon`$。该取整估计由 [Bettin–Chandee 定理 1](https://arxiv.org/pdf/1502.00769#page=2) 给出。注意 $`(a,b)=1`$ 由相容性自动实施，无须把两列系数耦合。密度恰为

```math
\frac{\mathbf1_{(a,b)=1}}{cab}.
```

具体地，按公比 $`1+\rho`$ 分割 $`a,b`$，$`\rho=H^{-F}`$。只保留可能有贡献的格。用下端点代替 $`xy>m^\kappa ab`$ 中的 $`a,b`$ 时，真值有变的点在两段总长 $`O(m\sqrt\rho)`$ 的区间内，见 023 第 4.1 节。用取整估计先取正系数估计边界，再在每个固定区间用带符号系数。权 $`(\log(xy)-\log a-\log b-t)^2`$ 展开后可分离，用分部求和恢复实变量。密度的绝对和至多 $`\sum_{c\mid m}c^{-1}(\sum_{a\le m}1/a)^2\ll H^3`$，故边界损失 $`\ll m\sqrt\rho H^5`$ 加有幂次节省的误差。格数是固定对数幂，$`c`$ 的个数是 $`m^{o(1)}`$。取 $`F`$ 充分大即可恢复精确截点。

在密度中固定 $`x,b,c`$，允许的 $`a`$ 是 $`U`$ 以上的区间，要求 $`(a,bm)=1`$。由第 3 节零次矩估计在可变上限处的版本和分部求和，内层为 $`O_N(H^{-N})`$，保留外面的 $`1/(bc)`$。这里上限小于 $`m^{3/4}`$，下限超过 $`m^{1/5}`$。这就消掉了整个区域。

### 同一办法也适用于旧截点

若仅在 [023 式 (1)](023-hyperbola.md) 的两边同时限制 $`(x,y)=1`$，该式仍成立。取该文互补后的 $`a,b`$ 和平方因子 $`r^2,s^2`$，在容斥前加上 $`(abrs,m)=1`$。平方因子截断的代价沿用该文。于是小 $`c`$ 的两模数为 $`c[r^2,a]`$ 与 $`Q=[s^2,b]`$，方括号表示最小公倍数。相容时两模数互素，密度至多 $`1/(cab)`$。在固定 $`x,b,c,r,s`$ 的主项中，若 $`(r,Q)>1`$ 则无贡献。否则写 $`a=lu`$，$`l=(a,r)`$，仅考虑平方自由的 $`a`$，此时 $`l\mid r`$，$`(u,mrQ)=1`$，密度为 $`1/(cr^2uQ)`$。因 $`r,s`$ 至多为固定对数幂，$`u>m^{1/3}`$ 且 $`mrQ\le m^2`$，仍可用上述零次矩。其余分格与边界按 023 第 4 节，保留 $`1/c`$ 后只多损失固定对数幂。结合 [017 式 (1)](017-absolute.md) 的非互素部分，就能在旧截断和中也删掉非互素数对，误差 $`o(m)`$。新公式 (1) 无须这一绝对尾界。

## 5. 只有一个余因子大

设 $`a>U,\ b\le U`$，交换两端时将区间也反射即可。用 $`d=x/a`$ 代替 $`a`$，保留 $`b`$，则

```math
d< x/U,\qquad dy>m^\kappa b,\qquad
\mu(a)=\lambda(x)\lambda(d)\mu^2(x/d),
```

其中 $`\lambda`$ 是刘维尔函数。固定 $`d,b`$ 后，前两个条件给 $`x`$ 的上下界。需要让一整格共用这个区间，才能使用 [014 第 2 节的单侧消去](014-parity.md)。

以公比 $`1+\rho`$ 分割 $`d\le m/U,\ b\le U`$，在不等式中用下端点。第一处变化只涉及 $`|x-Ud|\ll\rho m`$。对每个 $`d`$ 数倍数，所有这些点连同重数至多

```math
O\left(\rho m H+m/U\right).
```

对这些数对上的其余权用 Cauchy，平方矩由固定阶 $`\tau(x),\tau(y)`$ 的矩控制，损失固定对数幂。第二处变化需要 $`y\asymp m^\kappa b/d`$，且 $`y`$ 的范围长 $`O(\rho m)`$。由 $`y\ge m/H^K`$，

```math
d\ll H^K m^{\kappa-1} b,\qquad
\#\{(d,b)\text{ 可能涉及边界}\}\ll H^K m^{\kappa-2\epsilon}+U .
```

对每一对，实际整数点数至多 $`O(\rho m/[d,b]+1)`$。和起来使用 $`\sum_{d,b\le m}1/[d,b]\ll H^3`$，再乘 $`O(H^2)`$，取 $`F`$ 足够大，两处误差都满足要求。这里尤其需要在边界处重新计算 $`d`$ 的上限。

对每格的共同区间，把平方权展开为 $`\log d,\log y,\log b,t`$ 的多项式。展开 $`(x,m)=1`$ 和 $`\mu^2(x/d)`$，分别截断到 $`c\mid m,\ c\le m^\epsilon`$ 与 $`r^2\mid x/d,\ r\le H^J`$。大 $`c`$ 如第 4 节处理。漏掉大 $`r`$ 的点满足某个 $`r^2\mid x`$，点数至多 $`m\sum_{r>H^J}r^{-2}\ll m H^{-J}`$。即使计入容斥重数，每个点的总绝对权至多为 $`H^2`$ 乘两端约数函数的固定次幂。各格互不重叠，取 $`J`$ 足够大再用 Cauchy 即可。

现在把 $`d,r,c`$ 合并到模数 $`l=[dr^2,c]`$。它满足

```math
l\le m^{1/2+2\epsilon}H^{2J}\le m\exp(-H^{1/2}),\qquad
b\le m^{1/2-\epsilon}.
```

关键信息是 $`d,r,c`$ 都整除 $`l`$，故每个合并系数在去掉对数幂后至多为 $`\tau(l)^3`$，不再对 $`c`$ 单列误差。于是每格只需处理

```math
\sum_{x\in I'}\lambda(x)
  \left(\sum_{l\mid x}\alpha_l\right)
  \left(\sum_{b\mid m-x}\beta_b\right),
```

以及由 $`\log y`$ 引入的分部求和。两列系数分离，范围满足 014 第 2 节，故有任意对数节省，足以覆盖全部格。这完成了 (4) 和 (1) 的证明。

## 6. 每个根上的长度

对 $`(z,m)=1`$，模每个 $`p^j\Vert z`$ 的条件是 $`x\equiv0`$ 或 $`m`$，所以共有 $`2^{\omega(z)}`$ 个根。对代表元 $`r`$，写 $`x=r+zu`$，则

```math
\frac{x(m-x)}z=-zu^2+(m-2r)u+\frac{r(m-r)}z.
```

判别式总是 $`m^2`$。取 $`I=(0,m)`$ 时，每条数列都有 $`m/z+O(1)\ge m^{1-\kappa}-O(1)`$ 个整数点，计入莫比乌斯值为零的点。长度结论不适用于任意短的 $`I`$。

记 $`D(m)=D_0(m;(0,m))`$。按 [023 式 (3)](023-hyperbola.md) 的同一归约，原积分满足

```math
J(n)=D(n)-\frac1{2L_n}\sum_{j=1}^{L_n}
 \big(D(n-2^j)+D(n+2^j)\big)+n\mathfrak S(n)-M(n)+o(n).
```

目前没有上述带符号差的所需下界。即使取 $`t=0`$，固定一个小 $`z>1`$ 时仍有两个同时变化的线性因子。下一步检验能否把 (2) 的消去推广到带更多算术条件的低阶矩，从而移去整批小模数。

## 7. 核验范围

[Collapse.lean](../lean/Collapse.lean) 在 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 中严格通过，仅用标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Collapse.lean
```

| 定理 | 已核验内容 |
| --- | --- |
| BOC.Collapse.zeroMoment | 大于 1 的整数上除数莫比乌斯和为零 |
| BOC.Collapse.mixed | 平方展开后只保留混合项 |
| BOC.Collapse.join | 互素两端的除数和合并，允许任意实值函数 |
| BOC.Collapse.productKernel | 任意平移参数下未截断的乘积恒等式 |
| BOC.Collapse.automatic | 与和数互素的模数下，非互素数对的商符号为零 |
| BOC.Collapse.discriminant | 二次式的判别式恒等式 |

(1)、(2)、(4) 的估计、同余计数、解析输入与原题的归约均为纸面推导。原题未证。
