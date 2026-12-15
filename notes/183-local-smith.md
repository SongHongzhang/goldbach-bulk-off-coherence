# 183 · 从算术张量几何的局部量读出带符号的配对差

2026-12-16 · [题面](../README.md) · [上篇](182-cap-peak.md) · [Lean](../lean/LocalSmith.lean)

OpenAI 的 [12 月 11 日稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L473) 比较欧氏误差与整除条件下的秩。[12 月 14 日稿的矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L93-L111) 给出另一种选择。固定一个素数和一个尺度，可以读出全部 Smith 因子在这个素数处的加权和。下文用两个互逆方向的矩阵，在素数 3、尺度 1 精确恢复中心减移位的配对数。对原题需再做一次去权，误差为小量。

这里的局部公式直接由 Smith 标准形计算。没有使用两篇预印本的一般张量比较定理作为证明依赖。文中给出新表述及直接使用高度的不充分性，尚无局部差的逐点下界。

## 1. 两个矩阵

取 [180](180-cap-test.md) 的 $`S=[n/H^5,n]\cap\mathbb P`$，$`H=\log n,h=\log H`$。令 $`U=\{n\pm2^j:1\le j\le L_n\}`$，$`N=|U|=2L_n`$，$`s=|S|`$。对 $`w=n`$ 或 $`w\in U`$，在 $`S`$ 上定义

```math
 A_w(p,r)=\mathbf1_{p+r=w,\ p\ne r},\qquad
 C_w=I+2A_w,\qquad d_w=\tfrac12\sum_{p,r}A_w(p,r).
```

每条无序边占一块 $`\left(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\right)`$，每个孤点占一个 1。于是 $`C_w`$ 可逆，$`3C_w^{-1}`$ 为整数矩阵。定义两个直和

```math
 Z_+=\bigoplus_{v\in U} 3 C_v C_n^{-1},
 \qquad Z_-=\bigoplus_{v\in U} 3 C_n C_v^{-1}.
```

对非奇异整数矩阵 $`Z`$ 的正 Smith 因子 $`a_i`$，写

```math
 L_u(Z)=\sum_i u^{\mathrm{ord}_3(a_i)},\qquad 0< u<1 .
```

这正是 [12 月 14 日稿中的局部值](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 取指数，两个指标间距 1，$`u=3^{-\lambda}`$。本篇的有限恒等式为

```math
 \boxed{L_u(Z_+)-L_u(Z_-)=(1-u^2)\left(Nd_n-\sum_{v\in U}d_v\right).}\qquad (1)
```

## 2. 为什么没有公共核

在 $`\mathbb F_3`$ 上，$`\ker C_w`$ 由每条边的端点和向量生成，维数为 $`d_w`$。这是因为在边上两个坐标相等，在孤点必须为零。$`3C_w^{-1}`$ 在边上的块为

```math
 \begin{pmatrix}-1&2\\2&-1\end{pmatrix}.
```

它在模 3 下的像就是上述核。若 $`x`$ 同时属于 $`\ker C_n`$ 与 $`\ker C_v`$，其非零支撑对两个反射 $`p\mapsto n-p,v-p`$ 均封闭，因而对非零平移 $`v-n`$ 封闭。有限整数集无法满足这一点，除非为空。这里没有用素数分布，任意有限整数集都可以。

因此 $`3 C_v C_n^{-1}`$ 在模 3 下的秩为 $`d_n`$，反向为 $`d_v`$。两者相乘为 $`9I`$，所以所有 Smith 因子整除 9，反向因子是 9 除以对应的正向因子，次序颠倒。正向的 1、3、9 的重数依次为

```math
 d_n,\qquad s-d_n-d_v,\qquad d_v .
```

交换首尾即得反向。相减后中间一层完全消去，得到 (1)。这也解释了为什么改变尺度本身不会给出额外的符号约束。

## 3. 原题需要哪一个方向

取 $`u=1/3`$。记 $`B(a,a)`$ 为 [180](180-cap-test.md) 的真实对数权配对差。去掉每个和数可能有的一个自配对，代价为 $`O(H^2/n)`$。在 $`S`$ 上将两个对数的乘积换成 $`H^2`$，每对代价 $`O(Hh)`$，由 [003](003-energy.md) 的二元上筛，每个和数只有 $`O(nh/H^2)`$ 个配对。于是

```math
 B(a,a)=\frac{9H^2}{4nN}\big(L_{1/3}(Z_+)-L_{1/3}(Z_-)\big)+O(h^2/H).
 \qquad (2)
```

设 $`b_n=M_n(n)/n-A_n\mathfrak S`$ 为题面实际主弧中心减去移位奇异级数平均。由 [004](004-truncation.md)、[006](006-circle.md)、[007](007-clip.md)、[163 第 1 节](163-ap-gain.md)，原题左侧积分除以 $`n`$ 等于 (2) 的主项减去 $`b_n`$ 再加 $`o(1)`$。因此足够逐偶数证明某个固定 $`\eta>0`$ 下

```math
 L_{1/3}(Z_+)-L_{1/3}(Z_-)
 \ge \frac{4nN}{9H^2}(b_n-1/1152+\eta).\qquad (3)
```

这里左边的量未经除以矩阵阶数。若只控制两个局部值各自的小比例误差，误差可能比所需差值更大。两个矩阵的阶数均为 $`Ns\asymp n`$，固定余量只对应 $`n/H`$ 的尺度。

## 4. 三种直接用法的限制

**只截取素数坐标。** $`A_w`$ 的非零 Smith 因子全为 1，全部局部损失为零。若它为零矩阵，比较定理的非零前提也不满足。换用 12 月 11 日稿的秩下界，先取一整条反射置换，再删掉不在素数配对中的位置。如果原来有 $`r`$ 个 1，保留 $`k`$ 个，则每个删去的位置即使允许减掉任意偶整数，余差的绝对值仍至少为 1。相对 Frobenius 误差平方至少为 $`1-k/r`$，故定理给出的秩下界不超过已知的 $`k`$。

**只看仿射多项式的窗口。** [多项式窗口增量定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9823-L9844) 取共同扇区中的独立完整环输入。$`n-X`$ 与 $`v-X`$ 的非恒定系数均为 $`-1`$，最小重标赋值均为零，给出的窗口增量相同。若直接把输入改成仅取素数，完整环假设又需另证。

**将带符号矩阵的全部损失相加。** 令 $`T=\sum_{v\in U} A_v,D=NA_n-T`$，$`r=2d_n,m=\sum_v2d_v`$。支撑互斥，故

```math
 \|D\|_{\rm F}^2=N^2 r+m,\qquad
 B(a,a)=\frac{H^2}{nN^2}\big(\|D\|_{\rm F}^2-(N+1)m\big)+o(1).
```

在 [181 第 5 节](181-cap-swap.md) 第二类好中心上，$`m\asymp n/H`$。下界用每个移位的真实归一化配对接近奇异级数、偶数奇异级数有正下界，上界用 [004](004-truncation.md) 的移位平均。写 $`k_p`$ 为 $`T`$ 的行和。由 [106 式 (3)](106-critical-band.md)，$`\sum k_p^2\ll n/H`$，因为取子集只减小非负项且 $`\log p\gg H`$，$`N\asymp H`$。

这时 $`R=\mathrm{rank}(D)\asymp n/H`$。事实上，剪去 $`k_p>K`$ 的行列，损失的移位项数至多 $`2\sum k_p^2/K`$。取足够大的固定 $`K`$，再剪去中心配对涉及的行列，损失至多 $`2Kr=o(n/H)`$。剩下的矩阵算子范数至多 $`K`$，Frobenius 范数平方仍至少是 $`n/H`$ 的常数倍，由奇异值分解得秩下界。

设 $`G`$ 是非零 Smith 因子的几何平均。任一非零最大阶子式的绝对值至少为 $`G^R`$。按行用 Hadamard 不等式，中心行的范数平方至多 $`N^2+N`$，其余至多 $`e^{k_p}`$，故

```math
 G^2\le (N^2+N)^{r/R}\exp(m/R)=O(1).
```

对每个素数用算术平均不小于几何平均，[同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L239) 矩阵版给出的 $`\log\|D\|_{\rm F}`$ 下界至多 $`\log G`$。即便用全部非零奇异值的乘积加强为 $`\|D\|_{\rm F}^2\ge RG^2`$，这个右端也只有 $`O(n/H)`$。代入上面的配对公式，正项仅为 $`O(1/H)`$，而这批中心上 $`b_n\to\infty`$。这排除了对该矩阵直接套总高度的方法。没有排除在取总和前比较两个方向，或引入额外指标的构造。

## 核验范围

[LocalSmith.lean](../lean/LocalSmith.lean) 中 `apart`、`reflection`、`block`、`kernel`、`image`、`mass`、`firstScale`、`invisible` 已通过 Lean 4.36.0 严格检查，仅用标准三公理范围。它们核验有限支撑反射、模 3 核、边块、像空间同构、局部权差和偶数余差。Smith 因子合并、筛估计、谱界及归约是纸面论证。式 (3) 仍是缺口。
