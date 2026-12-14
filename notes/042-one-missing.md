# 042 · 缺少一个素因子时怎样选择和数

2026-12-14 · [题面](../README.md) · [前一篇](041-progression-mean.md) · [Lean](../lean/OneMissing.lean)

[040](040-even-bias.md) 的一致常数 $`0.90603\ldots`$ 在 $`p=13`$ 处不够。现在可以选和数。**先固定它的素因子，再乘以二的幂提高分母上限。** 对应的实零点代价也会增加，下面同时计算这两个变化。

## 1. 冻结命题的必要条件

假设冻结命题成立，令 $`\xi`$ 是导子 $`d`$ 充分大的偶实本原特征，$`p\mid d`$ 是奇素数，$`L=\log d`$。则下列各行都保证 $`L(\beta,\xi)\ne0`$，其中 $`1-\varepsilon/L^r\le\beta<1`$ 为实数。

| 条件 | $`r`$ | $`\varepsilon`$ |
| --- | --- | --- |
| $`p=13`$ | $`2`$ | $`1/4`$ |
| $`p=13`$ | $`81/80`$ | $`1/200`$ |
| $`3\le p\le29`$ | $`e/2`$ | $`1/100`$ |

第二行最终强于第一行。对 $`p\le11`$ 仍可用 040 的更强结论。以上都是纸面蕴含。未证明原题，也未发现违反这些条件的零点。

## 2. 选择和数并保留实零点

反设存在一列导子趋于无穷，有表中所说的实零点。取

```math
 D_0=\mathrm{lcm}\left(d,\prod_{\ell\le L}\ell\right),\qquad
 n=(D_0/p)2^j,\qquad L^r\le H=\log n< L^r+\log 2 .
```

乘积跑素数。因为 $`\log D_0=O(L)`$ 且 $`r>1`$，可以这样选非负整数 $`j`$。这是偶数，$`p`$ 在导子中只有一次方，所以 $`d/(d,n)=p`$。$`D_0`$ 只用于造数，[041](041-progression-mean.md) 取平均的模数仍按该文定义。

写 $`h=\log H`$、$`\lambda=(1-\beta)H\le\varepsilon+o(1)`$。因为 $`L=o(H/h)`$，有 $`d\le Y=\exp(c_0 H/h)`$。还须核实 $`\xi`$ 确在 [036](036-arc-list.md) 的表中。令 $`P=(n/2)^{1/100}`$，对模 $`d`$ 用 [Tao 讲义定理 2(ii)](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/)。此处 $`(1-\beta)L=o(1)`$，$`\log P/L\gg L^{r-1}`$，故 $`P\ge d^C`$ 对任意固定 $`C`$ 最终成立，两项相对误差均为 $`O(H^{-10})`$。乘特征再对单位类相加，减去素数幂，得

```math
 \sum_{P\le\ell<2P}\xi(\ell)\log\ell
 =-\int_P^{2P} v^{\beta-1}\,dv+O(PH^{-10}).
```

端点至多损失 $`O(H)`$，左边只求和于素数。积分 $`\gg P`$，若未入表则分部求和给出 $`O(PH^{-169})`$，矛盾。由 [038](038-arc-exception.md) 的唯一性和 041 式 (1)、(3)，必须有

```math
 \liminf\ \mathfrak S(n)
 \left(1-\frac{e^{-2\lambda}}{p-2}-\frac{M(n)}{n\mathfrak S(n)}\right)
 \ge -\frac1{1152}.
 \qquad (1)
```

由 [Mertens 公式，定理 6.3.1](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，

```math
 \mathfrak S(n)\sim e^\gamma\log L\,\frac{p-2}{p-1}\longrightarrow\infty .
```

这里 $`\ell>L`$ 且 $`\ell\mid d`$ 的素数至多 $`L/\log L`$ 个，倒数和至多 $`1/\log L`$。其他大素数只贡献绝对收敛乘积的尾部。

## 3. 把一次剔除改为下界

令 $`B_L`$ 为所有不超过 $`L`$ 的素数，$`F_A`$ 为 [008](008-divisors.md) 的分布函数。在 $`A`$ 中独立地以概率 $`1/\ell`$ 选择素数 $`\ell`$，$`F_A(x)`$ 就是乘积不超过 $`x`$ 的概率。对任何固定 $`1< u\le2r`$，

```math
 \frac{M(n)}{n\mathfrak S(n)}
 \ge F_{B_L}(L^u)-o(1).
 \qquad (2)
```

确实，题面上限 $`Q=\lfloor\log_2(n+2)\rfloor^2\sim L^{2r}/(\log 2)^2`$ 最终超过 $`L^u`$。删掉 $`p`$ 只会使概率增加，补入大于 $`L`$ 的素数至多损失上述倒数和。这里仅需 008 的相对误差。

记 $`w(k)=\mu(k)^2/\varphi(k)`$、$`U(x)=\sum_{k\le x}w(k)=\log x+O(1)`$，并记 $`Z=\prod_{\ell\le L}(1-1/\ell)^{-1}`$。008 在 $`u=2`$ 时只需剔除一个大素数。让 $`u`$ 超过 2 后，仍将每个坏素因子各扣一次。扣重对所需的方向有利，去掉余因子与该素数互素的限制也有利。因此

```math
 Z F_{B_L}(L^u)
 \ge U(L^u)-\sum_{L<\ell\le L^u}\frac{U(L^u/\ell)}{\ell-1}
 = (2u-1-u\log u)\log L+O_u(1).
```

末式用 $`\sum_{L<\ell\le L^u}1/\ell=\log u+O_u(1/\log L)`$ 和 $`\sum_{L<\ell\le L^u}(\log\ell)/\ell=(u-1)\log L+O(1)`$。改用 $`1/\ell`$ 的代价为 $`O_u((\log L)/L)`$。由此得到只需检验的严格不等式

```math
 e^{-\gamma}(2u-1-u\log u)>1-\frac{e^{-2\varepsilon}}{p-2}.
 \qquad (3)
```

若成立，(1) 左边为负无穷。这个结论由整列上的严格差距推出，无需知道 (2) 的误差趋零速率。

## 4. 常数核对

左边在 $`u=e`$ 达到最大，此时大于 $`0.5614\cdot1.71828>0.9646`$。表中第一行和第三行均可取此值。用 $`e^{-2\varepsilon}\ge1-2\varepsilon`$，两行的右边分别至多 $`1-0.5/11`$ 和 $`1-0.98/27`$。

第二行取 $`u=81/40`$，$`\log(81/40)<0.7056`$，故左边大于 $`0.5614\cdot1.62115>0.9101`$，右边至多 $`0.91`$。这也证明了表中的端点。常数 $`\gamma<0.5773`$ 可用以下整数运算复核。将调和和逐项向上取整，再减去 $`13\log 2`$，用 $`\log 2=2\sum_{k\ge0}3^{-2k-1}/(2k+1)>0.693147`$ 的前六项即可。

```python
s = sum((10**10 + j - 1) // j for j in range(1, 8193))
assert s == 95881904567
assert s - 13 * 693147 * 10**4 < 5773 * 10**6
```

[OneMissing.lean](../lean/OneMissing.lean) 在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 下严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/OneMissing.lean
```

`BOC.OneMissing.sieve` 证明有限非负权的重复扣除下界。`mertensFactor`、`thirteen`、`through29` 在显式假设 $`g\le0.5773`$ 下核验指数下界和 (3) 的后两行常数。调和和给出的假设、渐近式、特征入表与冻结命题的蕴含仍为纸面推导。

若 $`p`$ 随导子增长，左边的这个下界不再够用。下一步改用随截断变化的指数矩，同时控制 [004](004-truncation.md) 的绝对边界误差。
