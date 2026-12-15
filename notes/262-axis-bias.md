# 262 · 同一阈值同时控制二进局部斜率和整数换基

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisBias.lean)

[261](261-axis-gate.md) 给出两色碰撞的局部值。现在计算同一张量在三个位置各自作整可逆换基后的最小平方和。两个计算在一个特定的尺度有相同的临界点。

## 1. 整数换基的最小值

沿用 261 的 $`P\ge M,\ D=P+M`$ 与张量 $`T`$。记

```math
 B(T)=\min_{U,V\in{\rm GL}_D(\mathbb Z),\ W\in{\rm GL}_2(\mathbb Z)}
 \|(U\otimes V\otimes W)T\|_{\rm F}^2.
```

则

```math
 \boxed{B(T)=\min(2D,D+4M),\qquad 2D-B(T)=(P-3M)_+.} \qquad (1)
```

写 $`W`$ 的一行为 $`(a,b)`$。对应矩阵是

```math
 U\,\mathrm{diag}((a+b)I_P,(a-b)I_M)\,V^{\mathsf T}.
```

若 $`a+b`$ 为奇数，这个矩阵模 2 满秩，平方和至少为 $`D`$。若为偶数，则每项为偶数，且因 $`(a,b)\ne(0,0)`$，有理秩至少为 $`M`$，平方和至少为 $`4M`$。两行不可能均为偶和，否则模 2 有核。这给出下界。恒等换基和把颜色改成 $`(1,0),(1,2)`$ 分别给出两个上界。

## 2. 对准同一个临界点

记 $`V(z)`$ 为 261 的局部值取指数，$`z=2^{-\lambda}`$。对 $`0<z<1`$，两段在接点的一阶导数相等。由该篇式 (1)，

```math
 D-V'(z)=\left(P-\sqrt{PM/z}\right)_+.
```

一般取 $`z=1/c,\ c>1`$，差为 $`P-cM`$ 的正部乘 $`P/(P+\sqrt{cPM})`$。在正部非零时，乘子介于 $`1/2`$ 与 1 之间。取 $`c=3`$，即 $`\lambda=\log_2 3`$，有

```math
 \boxed{\tfrac12(2D-B(T))\le D-V'(1/3)\le 2D-B(T).} \qquad (2)
```

于是局部值恰达传输上界 $`4D/3`$、导数等于 $`D`$、没有整可逆换基能减少平方和，三者等价。直接读数时则为

```math
 4D/3-V(1/3)=
 \frac{(2D-B(T))^2}{9(\sqrt{P/3}+\sqrt M)^2}.
```

这解释了为何使用斜率时可把平方精度改为一次精度。

## 3. 从合数列生成行号

令 $`N`$ 为移位数，$`U_0=Nn/H^2`$。取 [260](260-axis-band.md) 的同一条整数列 $`L`$。对每条 $`x+y=w`$，中心复制 $`N|L(x)L(y)|`$ 行，移位复制 $`|L(x)L(y)|`$ 行。零份略去。中心颜色是乘积的反号，移位颜色是乘积的符号。设原行数为 $`r`$，颜色和为 $`A`$，则

```math
 |A|\le r,\qquad A=-U_0\mathcal D_n[L,L]_w .
```

记 $`\Delta`$ 如 [202 式 (4)](202-sieve-end.md)，取固定 $`\eta>0`$，设

```math
 K=\lfloor U_0(\Delta+1/1152-\eta)\rfloor,\qquad
 D=8(r+|K|+1).
```

把原来的行**全部加倍**，再添 $`3D/4-r-K`$ 条正行和 $`D/4-r+K`$ 条负行。两数为非负整数，新行数为 $`D`$，并有

```math
 P=3D/4+A-K,\qquad M=D/4-A+K,\qquad P\ge M.
```

这些操作只需每行的局部数据和 $`r,K`$，不需要事先求出 $`A`$。$`L`$ 的绝对值受固定除数幂控制，由 [217 第 2 节](217-ternary-pair.md) 有 $`r\ll U_0 v^{O(1)}`$。

## 4. 需要独立证明的下界

由 (1)，$`2D-B(T)=4(A-K)_+`$。因此以下三项中任证一项即可，均要求逐大偶数成立

```math
 \boxed{B(T)\ge 2D-o(U_0)
 \quad\Longleftrightarrow\quad V'(1/3)\ge D-o(U_0)
 \quad\Longleftrightarrow\quad
 V(1/3)\ge 4D/3-o(U_0^2/D).} \qquad (3)
```

确实，三种条件都给出 $`A\le K+o(U_0)`$。代回得 $`\Delta+\mathcal D_n[L,L]_w\ge-1/1152+\eta-o(1)`$，可把正余量减半代入 260 式 (4)。

直接使用 [12 月 14 日稿同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L239) 仍有量级差。只有 2 处可能损失。以自然对数计，几何值与局部值的差至多 $`\lambda(\log 2)/2`$，因为对 $`\lambda`$ 求导得到的损失斜率，在平台段为 $`(\log 2)z/(1+z)`$，另一段为 $`(\log 2)\sqrt{Mz}/(\sqrt P+\sqrt{Mz})`$。而整可逆轨道内最小高度至少为 $`(\log D)/2`$。即使每个尺度都选最好的这种换基，该定理给出的上限仍容许这里的全部损失曲线。此比较限于原三点张量及上述整可逆换基。

下一步检验张量幂是否能通过同时混合颜色词和行号词，严格降低每份的最小平方和。若换基最小值乘性成立，就需另找施加独立下界的对象。

[AxisBias.lean](../lean/AxisBias.lean) 严格核验 11 条声明，限标准三公理子集。包括两种偏置、平方差与斜率代数、偶数代价、最小值之差及方向传递。整数轨道最小值的秩论证、求导和渐近归约为纸面证明，(3) 与原题待证。
