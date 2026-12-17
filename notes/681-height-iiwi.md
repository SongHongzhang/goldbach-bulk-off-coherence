# 681 · 先配共轭或先消偶次，取模仍在全部中心超支

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightIiwi.lean)

用 [680](680-height-anianiau.md) 的最小奇数 $`k\ge h/\log h`$，平均遍及 $`z^k=-1`$。置 $`D=\lambda L/m`$（本文局部记号），

```math
 G(z)=D z^{-1}e_2(1+z/L),\qquad G_o(z)=(G(z)+G(-z))/2 .
```

后者先消去原式中所有偶次，用到了另一组根。对 $`g=G,G_o`$ 均有

```math
 \boxed{\mathbb E|\Re g|-\mathbb E\Re g\asymp
 \mathbb E|g|-\mathbb E\Re g\asymp SHV.} \qquad (1)
```

所以按共轭对带相位求和后再取模也不够。减去 [650](650-height-longtail.md) 的预算 $`8\lambda du=O(h)`$ 后仍成立。结论涉及平均模，不直接约束平均对数。

## 1. 二次项与同余尾

由 [639 式 (1)](639-height-sabrewing.md) 第一式和两素上筛，每个和数的带权行和为 $`O(Xh)`$。再用第二式与 [677 式 (2)](677-height-palila.md)，得 $`Y=O(h)`$。由于 $`|x_{it}|\le4`$，在单位圆上一致有

```math
 G(z)=Y+\sum_{j\ge1}c_j z^j+O(H^2/L),\qquad
 c_j=-\frac D{(j+1)!}\sum_{i< t} x_{it}^{j+1}.
```

这是把 $`(1+z/L)^{Lx}`$ 换成 $`e^{xz}`$，每对误差 $`O(1/L)`$。由 [678 式 (1)](678-height-apapane.md)，

```math
 -c_1\asymp SHV,\qquad |c_j|\ll SHV\,4^{j-1}/(j+1)! .
```

从 $`j=k-6`$ 起总尾为 $`o(1)`$，因为 $`\log(SHV)\le(2/3)h+O(\log h)`$ 而 $`k\log k\sim h`$。所以两平均均为 $`Y+o(1)`$，上界成立。写 $`z=e^{i\theta}`$。对 $`1\le j\le6`$，根正交性给

```math
 2\mathbb E[(\Re G)\cos(j\theta)]=c_j+o(1).
```

这包含次数同余于负 $`j`$ 的尾。取 $`j=1`$ 即得原式下界。对 $`G_o`$ 和偶数 $`j`$ 此式仍成立。

## 2. 不要求奇异级数增大

关键是证明

```math
 p(y)=546y^3-240y^5+32y^7,\qquad
 \sum_{i< t}p(-x_{it})\gg m^2 SV/H . \qquad (2)
```

写 $`b_i=B(i)/H`$，$`U_i=U(n-i)`$，$`y=2(b_t-b_i)(U_t-U_i)`$。由 678 第 1 节和 [661 第 2 节](661-height-kakapo.md) 的移位上界，

```math
 \sum_{i< t}|x_{it}+y|^3\ll
 m^2\big((Vh)^3/H+(HV)^{-3}+H^{-5}\big)=o(m^2 V/H).
```

第一项只计素数指示不同的对，最后一项含异常点。由 Hölder 和 678 的三阶矩，换成 $`p(y)`$ 的总误差为 $`o(m^2 SV/H)`$，因为单对误差至多常数乘 $`|x+y|(x^2+y^2)`$。

只需按 $`U_t=1,U_i=0`$ 定向。由 [671 第 3 节](671-height-wrybill.md)、素数定理和单端容斥，

```math
 \sum U_t b_t\sim mSV/(2H),\qquad \sum U_t\sim m/H,\qquad
 \sum b_i\sim mV/2 .
```

最后一式按 [575 第 1 节](575-height-auklet.md) 用 $`A-P`$，去掉素数总权 $`O(m)`$。对整数容斥，主项除以 $`mV`$ 后是 $`\log m-1-\sum_{z_0< p\le Y_0}(\log p)/p\sim H/2`$，此处 $`z_0,Y_0`$ 是 575 的筛点，取整费 $`X^{1/2+o(1)}`$。

非零的 $`2b_i`$ 在 $`[1-o(1),2+o(1)]`$ 中。所以双端都非零只占 $`O(m^2SV^2/H)`$ 对。其余对中，$`y`$ 的正部和、负部绝对和分别渐近于 $`m^2SV/H,m^2V/H`$。在 $`1\le |y|\le2`$ 有

```math
 \frac{p(y)}y=365-27T_3((5-2y^2)/3)\in[338,392],\qquad T_3(t)=4t^3-3t .
```

端点外延仅加 $`o(1)`$。因 $`p-1`$ 对奇素数均为偶数，

```math
 S\ge2\prod_{j\ge2,\ j\ne3,5}(1-j^{-2})=225/192,\qquad 338S-392\ge3S .
```

因此 (2) 成立。以有界函数 $`546\cdot3!\cos(2\theta)-240\cdot5!\cos(4\theta)+32\cdot7!\cos(6\theta)`$ 测试 $`\Re G_o`$，两倍平均等于 (2) 的和乘 $`D`$ 加 $`o(1)`$，得到 (1)。

**边界。** 此处没有断言三次项单独同向，也没有把消偶次后的平均当作逐交换上界。下一步在同一循环矩阵上保留投影，核实权共轭平均漏掉一个位置时的最小误差。

Lean 核谐波乘法、三次多项式及其区间、常数余量和有限和测试。解析与筛估计为纸面。
