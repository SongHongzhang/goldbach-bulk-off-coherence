# 335 · 必合数的格仍有主弧，最大能留下多少

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightLeak.lean)

[334](334-height-tri.md) 给了按模 3 限制第一素数的秩比较。若补数必为合数，全圆配对数为零。这里计算**同一格在题面主弧上的积分**。记 $`Q=Q_n`$，$`w=n`$ 或 $`w\in V`$。把 [001](001-multiples-of-six.md) 的 $`M(w)`$ 中第一个素数限为 $`a\bmod 3`$，$`a=1,2`$，再除以 $`n`$，记所得实部为 $`M_a(w)`$。

若 $`w\equiv a`$，则有

```math
 \frac1N\sum_{v\in V,\ v\equiv a\bmod 3}|M_a(v)|=o(1),
 \qquad
 \limsup_{\substack{n\to\infty,\ 2\mid n\\3\nmid n}} M_{n\bmod 3}(n)
 =\frac{\log 3}{3}(1-\log 2).
 \qquad (1)
```

右边约为 0.112，超过 $`1/1152`$。这是单个条件主弧项，不能据此判断次弧总量的正负。

## 1. 两个不同的截断

将 001 的 $`T`$ 在 $`[0,1)`$ 改为零，称为 $`T_1`$。对奇正整数 $`D_0`$ 定义

```math
 C_X(w;D_0)=\sum_{(r,D_0)=1}
 \frac{\mu^2(r)c_r(w)}{\varphi(r)^2} T_1(X/r).
```

取 $`D_0=3`$，暂略最后两个参数。实际弧宽给出

```math
 M_a(w)=\frac12 C_Q-\frac{c_3(w-a)}4 C_{Q/3}+o(1). \qquad (2)
```

在 001 第 2 节将第一因子按模 $`[3,r]`$ 的单位类作分部求和，第二因子仍用模 $`r`$，所以非平方自由分母无主项。若 $`3\nmid r`$，第一因子主项折半。若 $`r=3s`$，中国剩余定理把既约频率分成分母 3 与 $`s`$ 两部分。分母 3 的频率 $`j/3`$ 在两个因子的平均分别是 $`e(ja/3)/2`$ 和 $`-1/2`$，再乘 $`e(-jw/3)`$ 求和，即得 (2)。两类相加恢复原式。

若像 334 一样只数较小一端，再乘 2，式 (2) 仍成立。令 $`W_u=\int_0^u e(\beta t)\,dt`$。将较小一端截到 $`n/2`$ 时，反射给出 $`2\Re(W_{n/2}W_n e(-n\beta))=|W_n|^2`$。各分母求和后的系数为实数。移动端点 $`O(\sqrt n)`$ 和替换 $`w`$ 的连续相位都只损失 $`o(1)`$，因为只有对数幂个分母，且 $`|\beta|\le Q/n`$。

禁止格有 $`c_3(w-a)=2`$。取差 $`C_Q-C_{Q/3}`$ 后，移位平均即使取绝对值也趋零。事实上用 $`|c_r(v)|\le\sum_{d\mid r,d\mid v}\varphi(d)`$，写平方自由的 $`r=dt`$。移位中 $`d\mid v`$ 的比例至多 $`1/r_{d'}+1/L`$，其中 $`d'`$ 为奇部，$`r_{d'}`$ 为 2 的阶。由 [004 第 1 节](004-truncation.md)，

```math
 \sum_{d,t\ {\rm squarefree}}
 \frac1{\varphi(d)r_{d'}\varphi(t)^2}<\infty .
```

所以阶数项可逐项取极限，两个截断之差趋零。另一项贡献 $`O(\log(2Q)/L)`$。这也适用于有界移位权。

## 2. 截断差的统一估计

恢复任意奇数 $`D_0`$ 和偶数 $`w`$。定义

```math
 f(d)=\mu^2(d)\frac d{\varphi(d)}\mathbf1_{d\mid w,\ (d,D_0)=1},
 \qquad
 \kappa=\frac1Q\sum_{d\le Q}f(d)
 \prod_{p\nmid wD_0}\left(1-\frac1{(p-1)^2}\right).
```

这里乘积与求和指标无关。写 $`\lambda=\log(2Q)`$。一致地，对 $`b\ge1`$ 有

```math
 \boxed{C_Q-C_{Q/b}=\kappa\log b+
 O\left(\frac{(1+\log b)^2}{\sqrt\lambda}\right).} \qquad (3)
```

写 $`G_b(y)=T_1(y)-T_1(y/b)`$。按 [004 第 2 节](004-truncation.md) 的分解，左边等于

```math
 \sum_{(t,wD_0)=1}\frac{\mu(t)}{\varphi(t)^2}
 \sum_d\frac{f(d)}d G_b(Q/(td)).
```

现证内和为 $`(\log b)Q^{-1}\sum_{d\le Q} f(d)`$，误差 $`O((1+\log(bt))^2/\sqrt\lambda)`$。这样外和绝对收敛即得 (3)。有 $`\sum_{d\le X}f(d)\ll X`$，只须把 $`d/\varphi(d)`$ 展开为 $`\sum_{e\mid d}\mu^2(e)/\varphi(e)`$。由 $`0\le G_b(y)\ll\min(1,b/y)`$ 和二进分段，内和 $`\ll1+\log b`$，故只需考虑 $`bt\le Q^{1/4}`$。

称 $`p\mid w,\ p\nmid D_0`$ 的素数为允许素数，令 $`S`$ 为不允许且不超过 $`Q`$ 的素数倒数和。以下两种情形都用一个简单估计。对 $`a=f`$ 或 $`a=|g|`$，其中 $`f=1*g`$ 是 Dirichlet 卷积，均有

```math
 \sum_{d\le X}a(d)\log d\ll X\sum_{m\le X}a(m)/m.
```

确实按素数幂恰除分解对数，去掉互素条件。局部系数有界，只有一次与二次幂，故用切比雪夫上界即可。

**若 $`e^S\ge\sqrt\lambda`$。** 欧拉乘积给 $`\sum_{m\le Q}f(m)/m\ll\lambda e^{-S}`$。于是 $`\sqrt Q\le X\le Q`$ 时，$`\sum_{d\le X}f(d)\ll X/\sqrt\lambda`$。这里 $`d\le\sqrt X`$ 用粗界。由 $`G_b`$ 的上界再作二进分段，内和 $`\ll(1+\log b)/\sqrt\lambda`$，其中 $`d\le\sqrt Q`$ 总共只花 $`O(bt/\sqrt Q)`$。所比较的主项也在误差内。

**若 $`e^S<\sqrt\lambda`$。** 允许素数处 $`g(p)=1/(p-1),\ g(p^2)=-p/(p-1)`$，其余素数处 $`g(p)=-1,\ g(p^2)=0`$。所以 $`\sum_{m\le Q}|g(m)|/m\ll e^S`$，上面的对数估计给出每个 $`[\sqrt Q,Q]`$ 内的二进块上 $`\sum |g(m)|/m\ll1/\sqrt\lambda`$。

令 $`F(y)=\sum_k T_1(y/k)/k`$。对 $`y\ge1`$，

```math
 F(y)=\log y+c+O(y^{-1/2}).
```

从调和和式扣去 $`(1-T(1/u))/u`$ 在 $`u=k/y`$ 的黎曼和即可。该函数有界，导数为 $`O(1/u)`$，故首格单估后总误差 $`O(\log(2y)/y)`$。把 $`f=1*g`$ 代回，需对下式按 $`g(m)/m`$ 求和，$`m\le Q`$，$`y=Q/(tm)`$，

```math
 F(y)-F(y/b)-\log b\,\frac{\lfloor Q/m\rfloor}{Q/m}.
```

当 $`y\ge b`$ 时绝对值 $`\ll\sqrt{btm/Q}`$，取整项用 $`\log b\ll\sqrt b`$。否则为 $`O(1+\log b)`$。故 $`m\le\sqrt Q`$ 的总损失 $`O(\sqrt\lambda Q^{-1/8})`$。较大的 $`m`$ 用上述二进块估计，先求几何级数，最后至多 $`O(1+\log(bt))`$ 块用粗界。内和估计得证。

## 3. 尖锐上界

取回 $`D_0=3`$。设 $`a(d)=\mu^2(d)d\mathbf1_{3\nmid d}/\varphi(d)`$，则 $`\sum_{d\le X}a(d)=(2/3+o(1))X`$。事实上像上面一样写成常数 1 与乘法函数的卷积，此时只排除 3，后者除以指标后绝对可和，每个允许素数的局部和为 1，3 处为 $`2/3`$。

若 $`z\sim H=\log n`$，在 $`d\le Q`$ 中只保留所有素因子不超过 $`z`$ 的项，则

```math
 \frac1Q\sum_{\substack{d\le Q\\P^+(d)\le z}}a(d)
    =\frac23(1-\log2)+o(1).
```

约定 $`P^+(1)=1`$。把 $`z`$ 换成 $`\sqrt Q`$ 只改变 $`o(1)`$，因为这两个截点相差常数倍，其间素数倒数和趋零，单个素数 $`p`$ 的倍数权至多 $`O(Q/p)`$。大于 $`\sqrt Q`$ 的素因子至多一个。逐个扣去 $`a(p)\sum_{m\le Q/p}a(m)`$，由素数倒数和渐近式，除以 $`Q`$ 后共扣去 $`(2/3)\log2+o(1)`$。使用内和渐近式时可先排除 $`p>Q/\log Q`$，其倒数和趋零。

对 $`w=n`$，大于 $`H`$ 且整除 $`n`$ 的素数至多 $`H/\log H`$ 个，其倒数和趋零。故 $`\kappa`$ 不超过上式右边加 $`o(1)`$。反过来，取 $`n=\prod_{p\le z,\ p\ne3}p`$，则 $`H\sim z`$，全部这些平方自由数都整除 $`n`$，而 $`\kappa`$ 中的乘积趋于 1。由 (2)、(3) 得 (1)。

因此禁止格的全圆项虽为空，删去其主弧会引入不可接受的中心误差。下一步检查多个禁止条件叠加时，式 (3) 的单个对数项能否被容斥精确消去。

[HeightLeak.lean](../lean/HeightLeak.lean) 严格核验八条有限声明，包括复数反射代数、分母合并和误差换算。积分、统一估计及上极限为纸面证明，原题未证。
