# 180 · 限制素数权后，一个筛权就能控制中心损失

2026-12-15 · [题面](../README.md) · [上篇](179-block-sign.md) · [Lean](../lean/CapTest.lean)

[179](179-block-sign.md) 的反例允许在部分素数上把权提高固定比例。把 [172](172-cycle-weight.md) 的素数上限加回来后，检测中心损失只需一个非负筛权。这里直接测素数端，筛权放在互补整数上。若只测两端权的乘积，还需处理另一端可能增加的部分。

## 1. 逐个和数的估计

固定充分大的偶数 $`n`$，令 $`H=\log n,\ h=\log H,\ M=H+2,\ I=[n/H^5,n]`$。写 $`S=I\cap\mathbb P`$，$`a_p=\log p`$，任取 $`0\le b_p\le M`$，两列都在 $`S`$ 外补零。对 $`v=n`$ 或题面移位，令

```math
 F_v(b,b)=\frac1n\sum_{p\in S,\ v-p\in S} b_p b_{v-p},\qquad
 B(b,b)=F_n(b,b)-A_n F_v(b,b) .
```

用 $`m`$ 表示 $`S`$ 上常数 $`M`$ 的列。取 $`2\le D\le n^{1/8}`$，第 2 节构造实除数和 $`T_{v,D}`$，使平方只用 $`d\le D^2`$，系数至多 $`\tau(d)^4`$。定义

```math
 L_{v,D}(b)=\frac Mn
 \sum_{\substack{p\in S\\ v-p\in I}}(M-b_p)\, T_{v,D}(v-p)^2 .
```

这里只在一端限为素数。记 $`W(v)=v/\varphi(v)`$。下面证明

```math
 \begin{aligned}
 0&\le F_v(m,m)-F_v(b,b)\le 2L_{v,D}(b),\\[2pt]
 0&\le L_{v,D}(a)\ll\frac{W(v)}{\log D}.
 \end{aligned}\qquad (1)
```

第一行只用 $`M^2-b_pb_q\le M((M-b_p)+(M-b_q))`$，再利用配对的对称性。配对处 $`T_{v,D}(q)=1`$，其余项非负。

所以一个带符号的除数测试

```math
 \frac Mn\sum_{\substack{p\in S\\v-p\in I}}
       (a_p-b_p)T_{v,D}(v-p)^2\le e_v
 \qquad (2)
```

即给出 $`F_v(a,a)-F_v(b,b)\le 2e_v+O(W(v)/\log D)`$。只要 $`e_n=o(1)`$ 且 $`\log D/h\to\infty`$，中心的下降就趋于零。可取 $`D=\exp(h^2)`$，远小于任意固定正幂。这个推断对每个充分大的偶数成立。

## 2. 两个不同筛限的平方

沿用 [011](011-square.md) 的局部函数。对素数 $`\ell`$ 和平方自由数 $`d`$ 记

```math
 \psi_\ell(t)=\frac{1-\ell\mathbf1_{\ell\mid t}}{\ell-1},\qquad
 \psi_d(t)=\prod_{\ell\mid d}\psi_\ell(t).
```

设

```math
 G_v(D)=\sum_{\substack{d\le D\\(d,v)=1}}\frac{\mu^2(d)}{\varphi(d)},
 \quad T_{v,D}(t)=\frac1{G_v(D)}
 \sum_{\substack{d\le D,\ (d,v)=1\\ d\ {\rm squarefree}}}\psi_d(t).
```

若 $`t`$ 无不超过 $`D`$ 的素因子，筛权等于 1。把 $`\psi_d`$ 按整除条件展开，$`j\mid t`$ 的系数绝对值至多 $`j/\varphi(j)`$，因为所有 $`j\mid d`$ 项的 $`1/\varphi(d)`$ 之和至多 $`G_v(D)/\varphi(j)`$。平方后按最小公倍数分组即得第 1 节系数界。此外

```math
 G_1(D)\ge\sum_{r\le D}1/r,\qquad
 G_1(D)\le G_v(D)\prod_{\ell\mid v}(1+1/(\ell-1))=G_v(D)W(v).
```

第一式把所有素因子集合恰为 $`d`$ 的整数的倒数加起来，得到 $`1/\varphi(d)`$。第二式把整除 $`v`$ 的素因子分出。

令 $`U=n^{1/8}`$，$`R=T_{1,U}`$。对 $`x`$ 的区间 $`J\subset I`$，有

```math
 \sum_{x\in J\cap\mathbb Z} R(x)^2 T_{v,D}(v-x)^2
 \ll\frac{|J|}{G_1(U)G_v(D)}+n^{1/2+o(1)} .\qquad (3)
```

先把左端展开为两侧除数和。每组相容同余的计数为区间长度乘以自然密度加 $`O(1)`$。两侧分别有 $`U^2,D^2`$ 个候选，系数至多 $`n^{o(1)}`$，给出所示余项。

为估计密度项，回到四个平方自由指标的展开，对各素数取独立均匀余类。单个 $`\psi_\ell`$ 均值为零，平方均值是 $`1/(\ell-1)`$。如果只在一侧出现，必须在该侧出现两次才有贡献。如果两侧都出现，必有 $`\ell\nmid v`$，两个禁类不同。此时对 $`i,j\in\{1,2\}`$，

```math
 \big|\mathbb E\,\psi_\ell(x)^i\psi_\ell(v-x)^j\big|
 \le\frac{2}{\ell(\ell-1)}+\frac1{(\ell-1)^2}.
```

这是按 $`x=0,v`$ 和其余类分别计算。特别是 $`i=j=1`$ 时均值恰为 $`-1/(\ell-1)^2`$。先固定在两侧都出现的素数及它们各自占据的指标。每个素数有至多九种选择，绝对贡献的总和由 $`\prod_\ell(1+O(\ell^{-2}))`$ 控制。余下素数在单侧成对出现，保留原上限后两侧的总和分别至多 $`G_1(U),G_v(D)`$。除以两个归一化因子的平方就得 (3)。若 $`\ell\mid v`$ 仍让第二侧包含它，上述局部估计将失效。

对 $`p\in S`$ 有 $`R(p)=1`$。把 $`I`$ 按 $`ne^{-j-1}< p\le ne^{-j}`$ 切段，$`0\le j\le5h`$。每段 $`M-a_p\le j+3`$。应用 (3)，由 $`\sum_{j\ge0}(j+3)e^{-j}\ll1`$ 得

```math
 L_{v,D}(a)\ll\frac M{G_1(U)G_v(D)}+n^{-1/2+o(1)}
 \ll \frac{W(v)}{\log D}.
```

这比逐点扣除 $`5h+2`$ 少损失一个 $`h`$，也不需要素数分布定理。

## 3. 传回原题的方向

两列都与上限列比较，由 (1) 得

```math
 \begin{aligned}
 B(a,a)&\ge B(b,b)-2L_{n,U}(a)-2A_n L_{v,D}(b),\\[2pt]
 B(b,b)&\ge B(a,a)-2L_{n,D}(b)-2A_n L_{v,U}(a).
 \end{aligned}\qquad (4)
```

[004](004-truncation.md) 的乘法阶平均给出 $`A_nW(v)\ll1`$。具体地，$`W(v)\ll\mathfrak S(v)`$，按 004 第 1 节把奇除数截到 $`\exp(\sqrt H)`$，周期项可求和，端点项为 $`O(1/\sqrt H)`$，截断尾部为 $`O(h^2/\sqrt H)`$。另有 $`W(n)\ll h`$。所以第一行的 $`2L_{n,U}(a)=O(h/H)`$，第二行的 $`2A_nL_{v,U}(a)=O(1/H)`$。差别在于所需的比较列测试各在哪一端。

**充分条件。** 若固定 $`\eta>0`$，每个充分大的偶数均能找到上述 $`b`$ 满足

```math
 B(b,b)-M_n(n)/n+A_n\mathfrak S\ge -1/1152+\eta,
 \qquad 2A_n L_{v,D}(b)\le\eta/2 ,
```

则由第一行可把下界传回 $`a`$。例如让 $`D\to\infty`$ 任意缓慢，并且只在移位平均上要求 (2) 的 $`A_ne_v=o(1)`$，就足以满足第二个条件。真实素数截到 $`I`$ 至多改变每个归一化配对 $`O(H^{-3})`$，再用 [006](006-circle.md)、[007](007-clip.md) 和 [163 第 1 节](163-ap-gain.md) 的移位主弧估计即可合并到原题。有限主弧 $`M_n(n)`$ 未换成完整奇异级数。

这个条件尚未由独立方法实现。第二行回答的是另一问题，即比较列会不会过低。它说明 [179](179-block-sign.md) 那种下降若再满足素数权上限，就一定会在合适的中心单端测试中暴露。

## 4. 只测两端的乘积会怎样

假设手里的测试在 (2) 中用 $`a_p-b_p c(v-p)`$ 代替 $`a_p-b_p`$，其中 $`c`$ 是互补整数上的乘数。由

```math
 a_p-b_p\le a_p-b_p c(v-p)+M(c(v-p)-1)_+
```

可知还需加上

```math
 \frac{M^2}{n}\sum_{\substack{p\in S\\v-p\in I}}
    (c(v-p)-1)_+ T_{v,D}(v-p)^2 .
```

若像 179 那样只改短半边，在中心取 $`p< n/2-\sqrt n`$ 的测试，$`c(n-p)=1`$，此项为零。另一半不变，每个受影响的有序配对可交换到这一侧，故同样得到中心损失上界。一般情形若 $`c(y)\le M/\log y`$ 对所有 $`y\in I`$ 成立，也可用 (3) 对 $`y`$ 切段给出 $`O(W(v)/\log D)`$ 的代价。只给素数设上限时，合数端没有这个保证。

[CapTest.lean](../lean/CapTest.lean) 中 `localMean`、`pair`、`test`、`direction` 和 `productTest` 已在 Lean 4.36.0 与 [009](009-marks.md) 的 Mathlib 上严格通过，仅用标准三公理范围内的公理。`test` 对有限集合及其配对子集上的对合核验了第一行的上界。局部均值只核验了两个一次因子的代数化简。筛和、渐近估计及到完整命题的推论是纸面论证。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/CapTest.lean
```
