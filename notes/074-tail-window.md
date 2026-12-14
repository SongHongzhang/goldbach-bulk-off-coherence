# 074 · 从右尾回到一个乘法区间

2026-12-14 · [题面](../README.md) · [前一篇](073-marked-swap.md) · [Lean](../lean/TailWindow.lean)

[073](073-marked-swap.md) 在小素数补齐后用逐枚选取证明越界。换用整个随机乘积的右尾，再标记一个素因子，可以把指数中的常数从 $`+21`$ 降至任意大于 $`-1`$ 的固定数。

## 1. 对原积分的推论

沿用 [072](072-scale-cover.md) 的 $`X,Z,Y,H,h,k`$ 及点数范围，记

```math
 t=\log k,\qquad g_c=\frac{2h}{k}(t-c),\qquad y_c=\exp(g_c).
```

任取固定 $`\epsilon>0`$。深度门槛常数充分大时，072 的覆盖模数可以取在

```math
 (n/Z)\exp(-y_{1-\epsilon})\le q\le (n/X)\exp(\sqrt h).
 \qquad (1)
```

以下的估计均为纸面推导。第 3 节另用一个模型说明，如果不限制负修正的来源，常数 $`-1`$ 两侧会有不同表现。

## 2. 少掉一段小素数后仍可作指数倾斜

在 073 中改取 $`P_0=y_{1-\epsilon/3}`$ 和 $`P_1=y_{1-2\epsilon/3}`$。第 1 至 4 节只需要 $`P_1/P_0`$ 趋于无穷、$`1/\log P_1=O(k/h)`$ 和步长估计，均保持成立。为重做第 5 节，记 $`c=1-\epsilon/3`$，$`y=y_c`$，$`x=q_0`$。令 $`S`$ 为 $`(B,y]`$ 内除至多 $`O(h^{1/4})`$ 枚以外的全部素数，其中 $`B=\lfloor h^{24}\rfloor`$。

沿用 [044 第 3 节](044-prime-tail.md) 的记号，将随机乘积改成 $`V_S`$。对 $`|r-t|\le1`$，删去所有不超过 $`B`$ 的素数，对对数矩母函数及其一阶导数的影响合计

```math
 \ll (1+t)\frac{\log B}{g_c}=o(1).
```

这是因为 $`t\log B/g_c=o(1)`$，可逐项使用 $`e^v-1\ll v`$ 和带对数的 Mertens 估计。其余删除项合计 $`O(kh^{1/4}/B)=o(1)`$。故 044 式 (5) 仍成立。令 $`u=\log x/g_c`$，在新均值 $`u+3\sqrt u`$ 处倾斜，独立性与方差不超过均值的论证不变，得到

```math
 \log\Pr(V_S>x)=-k+(1-c+o(1))k/t.
```

因为 $`\log W_S=k-O(t+\log k)`$，未归一化的右尾 $`N=N_S(x)=W_S\Pr(V_S>x)`$ 趋于无穷。要用的是截点左边的质量 $`I=U_S(x)-U_S(x/y)`$。对 $`d>x`$ 展开 $`\log d`$，写 $`d=pr`$。此时 $`r>x/y`$，故

```math
 \begin{aligned}
 N\log x
 &\le\sum_{d>x}w_S(d)\sum_{p\mid d}\log p\\[3pt]
 &\le (I+N)\sum_{p\in S}\frac{\log p}{p-1}
 \le (I+N)(\log y+O(1)).
 \end{aligned}
```

于是 $`I\gg (k/t)N`$。073 第 5 节的 $`A'`$ 含有 $`S`$，待删素数 $`p>P_1>y`$，所以所需的左侧区间总权至少为 $`I`$。由 073 的有界误差公式可逐个删除。最后 $`O(P_1)=o(y_{1-\epsilon})`$，得到 (1)。

## 3. 只有一个指定模数的模型

取素数 $`d\in[Y^{3/2},2Y^{3/2}]`$。记 $`C=1/1152`$，在区间 $`[n,2n]`$ 的偶数 $`m`$ 上定义

```math
 \begin{aligned}
 a&=\frac{C}{e^\gamma g_{1+\epsilon/2}},\\[3pt]
 D(m)&=\mathfrak S(m)-M(m)/m
 -a\,\mathbf1_{d\mid m}\mathfrak S(m).
 \end{aligned}
```

这里 $`M`$ 是题面主弧，符号同 044。只在本节把 072 中的 $`J(m)/m`$ 换成 $`D(m)`$，计数记为 $`X_*,Z_*`$。对任意固定的深度常数，充分大时

```math
 (n/Y^2)\exp(h^3)\le X_*\le Z_*
 \le(n/d)\exp(-y_{1+\epsilon}) .
 \qquad (2)
```

因此对这个模型中的指定模数 $`d`$，不能把 (1) 的损失改为 $`y_{1+2\epsilon}`$。这里没有断言实际零点能给出该修正，也没有限制任意构造的其他覆盖模数。

### 上界

由 [063 式 (7)](063-marked-tail.md)，主弧损失至少为 $`-O(1/\sqrt h)`$。故违反必须有 $`d\mid m`$ 且

```math
 W(m)=m/\varphi(m)\ge\mathfrak S(m)
 \ge e^\gamma g_{1+\epsilon/2}(1-O(h^{-1/2})).
```

取 $`z=y_{1+3\epsilon/4}`$。不超过 $`z`$ 的素数对 $`W(m)`$ 的贡献至多 $`e^\gamma\log z+O(1)`$。于是违反点满足

```math
 \sum_{p\mid m,\ p>z,\ p\ne d} -\log(1-1/p)\gg_\epsilon 1/t .
```

将左边乘 $`z`$ 后取指数，对 $`m=dv`$ 的所有 $`v\le2n/d`$ 求和。展开非负乘积并用倍数计数，得到上界

```math
 \frac{2n}d\prod_{z< p\le2n}
 \left(1+\frac{(1-1/p)^{-z}-1}p\right)\ll n/d .
```

因为每个新增项为 $`O(z/p^2)`$，其和有界。故 $`Z_*\ll(n/d)\exp(-c_\epsilon z/t)`$，足以推出 (2) 的上界。

### 下界

令 $`w=y_{1+\epsilon/4}`$，$`R=d\prod_{p\le w}p`$。有 $`\log(R/d)=(1+o(1))w=o(H)`$。在区间内的 $`R`$ 倍数中，额外素因子的倒数和均值为 $`O(1/w)`$，因为每个 $`p\nmid R`$ 整除的比例至多 $`O(1/p)`$。至少一半的倍数该和为 $`O(1/w)`$。

对这些倍数，$`\mathfrak S(m)\ge e^\gamma\log w+O(1)`$，由初段的 Mertens 乘积和外部平方倒数和即得。按 044 式 (4)，仅用初段时，在 $`(\log m)^2`$ 处的未归一化右尾为 $`o(1/t)`$，因为对数至多为 $`(-\epsilon/4+o(1))k/t`$。这里把 $`q_0`$ 换成 $`(\log m)^2`$ 只使 044 的 $`u`$ 改变 $`O(1/\log w)`$。加上 $`d`$ 及额外素因子后，含新增因子的总权为 $`O(h/w)`$。故由 063 式 (7)，主弧损失是 $`o(1/t)`$。而

```math
 a\mathfrak S(m)\ge C\left(1+\frac{\epsilon/4+o(1)}t\right).
```

因为 $`k/h=o(1/t)`$，这些倍数均为深度违反点，$`X_*\gg n/R`$，推出 (2) 的下界。

## 4. 核验范围

[TailWindow.lean](../lean/TailWindow.lean) 在 Lean 4.36.0 下严格通过，仅用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.TailWindow.marked | 从逐行标记下界与逐列上界得到左窗与右尾的线性不等式 |
| BOC.TailWindow.rare | 总权归一化后由逐项下界控制例外数 |

式 (1) 尚未形式化。式 (2) 只说明模型的限制，不能据此反驳冻结命题。
