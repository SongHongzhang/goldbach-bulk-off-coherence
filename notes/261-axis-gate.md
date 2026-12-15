# 261 · 两种颜色在模 2 后重合，局部值出现一段平台

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisGate.lean)

[258](258-axis-bit.md) 的颜色由两个独立基向量表示，各有限处都没有损失。这里仍只用两种颜色，改为 $`(1,1)`$ 与 $`(1,-1)`$，并把颜色点放在行号线段的延长线上。下面的计算对每一个满足 [OpenAI 12 月 14 日稿公理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L135-L191) 的局部泛函单独成立。

## 1. 分段公式

令 $`P\ge M\ge0,\ D=P+M>0`$ 为整数。把三个指标依次放在 $`0,1,2`$，写

```math
 T=\sum_{a=1}^D e_a\otimes e_a\otimes (1,\epsilon_a),
 \qquad \epsilon_a=\begin{cases}1&a\le P,\\-1&a>P.\end{cases}
```

在 2 处取尺度 $`\lambda>0`$，记 $`z=2^{-\lambda}`$，$`V(z)=\exp\Pi_{2,\lambda}(T)`$。则

```math
 \boxed{V(z)=
 \begin{cases}
 D(1+z)&Pz\le M,\\ (\sqrt P+\sqrt{Mz})^2&Pz>M .
 \end{cases}} \qquad (1)
```

几何值与所有奇素数处的值取指数后均为 $`(\sqrt P+\sqrt M)^2`$。这是因为颜色矩阵的行列式为 $`-2`$，在这些地方可以双向整变换到独立基向量。两块按三点直和相加，平均宽度为 2，各块行号在距离 1 上传递。若 $`M=0`$，直接删去颜色腿，公式也成立。以下设 $`M>0`$。

## 2. 张量幂的上界

在 2 处作整可逆变换，把两个颜色向量改成 $`(1,0),(1,2)`$。取 $`k`$ 次张量幂，按行号词中负号位置数 $`m`$ 和颜色输出词中第二坐标位置数 $`j`$ 分块。只有 $`0\le j\le m\le k`$ 可能非零。提出 $`2^j`$ 后，块为

```math
 B=\sum_a e_a\otimes e_a\otimes v_{S(a)},\qquad
 (v_S)_J=\mathbf1_{J\subset S},\quad |S|=m,\quad |J|=j,
```

其中 $`S(a)`$ 是负号位置集，行号词个数 $`N=\binom km P^{k-m}M^m`$。把中点移到左、右端点之一，使用[联合凸性](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L837-L846) 与两点矩阵公式。合并后两点距离为 2，两个秩上界分别为 $`\binom kj`$ 和 $`N`$。故

```math
 \Pi_{2,\lambda}(B)\le\log N+\log\binom kj. \qquad (2)
```

投影到块是整映射。反向用[普通和界](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L298-L305)，将所有块放回的值至多是最大块值加 $`4\log(k+1)`$。最大块值中要计入 $`j\log z`$。

## 3. 模 2 下的包含矩阵

记所有 $`v_S`$ 在模 2 后张成的秩为 $`r`$。若 $`j\le\min(m,k-m)`$，则

```math
 r\ge\binom kj-\binom k{j-1}\ge\frac1{k+1}\binom kj . \qquad (3)
```

$`j=0`$ 时按秩 1 计。对每个 $`J=\{b_1<\cdots<b_j\}`$ 满足 $`b_i\ge2i`$ 的集合，依次选择互异 $`a_i<b_i`$，避开整个 $`J`$。第 $`i`$ 步至少有 $`b_i-i-(i-1)\ge1`$ 个选择。再从所有配对位置之外固定 $`m-j`$ 个位置，这是由 $`m+j\le k`$ 保证的。

每对 $`(a_i,b_i)`$ 任选一个，和固定位置一起作为 $`S`$。把这 $`2^j`$ 个向量相加。凡是没有遇到某一对的列，翻转该对的选择使其在模 2 后抵消。遇到全部对的列只能每对取一位，恰好出现一次。所以所得向量以 $`J`$ 为字典序最大非零列。不同 $`J`$ 的向量线性独立。

满足条件的 $`J`$ 恰有 (3) 第一项所写的差值。把入选与未入选作两种步，坏路径在入选数首次多一时翻转前缀，恰得到所有选 $`j-1`$ 位的路径。逆向在未入选数首次多一时翻转即可。

## 4. 从秩到局部值

保留颜色矩阵的一组 $`r`$ 个独立列。投影后仍记对应行向量为 $`v_{S(a)}`$。对任意行号词子集 $`E`$，

```math
 \dim\mathrm{span}\{v_{S(a)}:a\in E\}\ge r|E|/N .
```

确实，位置置换及各位置内分别重排行号的两种颜色类在行号词上传递，在投影前保持每个子集的秩。投影保持整个行空间的维数，因而也保持所有子集的秩。将一组基的行号按该有限群均匀平移，与 $`E`$ 相交的期望个数为 $`r|E|/N`$。

以中点行号为切片，矩阵为 $`e_a v_{S(a)}^{\mathsf T}`$。若输入子空间 $`U`$ 维数为 $`d`$，使该切片像为零的行向量都落在 $`U^\perp`$。上式说明至多有 $`N(r-d)/r`$ 个这样的行号。因此所有切片像之和维数至少为 $`Nd/r`$，正是 [200 式 (2)](200-sum-pivot.md) 的维数条件。

按 200 第 3 节矩形收缩，两个距离都取 1。具体地，接入维数为 $`rL, NL-r-1`$ 的两条线，模 2 可收缩到满列秩 $`r(NL-r-1)`$。故

```math
 \Pi_{2,\lambda}(B)\ge
 2\log(r(NL-r-1))-\log(rL)-\log(NL-r-1).
```

令整数 $`L`$ 趋于无穷，得到 $`\log N+\log r`$。此步直接在给定尺度使用单位子式，没有假定固定局部泛函对距离齐次。

## 5. 最优块与方向

写 $`\mathcal H`$ 为二元熵，$`t=m/k,\ u=j/k`$。由 (2) 及普通和界，除以 $`k`$ 后取极限得到上界

```math
 \max_{0\le u\le t\le1}
 \{\mathcal H(t)+(1-t)\log P+t\log M
       +\mathcal H(u)+u\log z\}.
```

由 (3) 及第 4 节，若再限 $`t\le1/2`$，相同表达式给出下界。可取整逼近最优点，秩损失至多 $`\log(k+1)/k`$。

不加次序时两个极大点分别是 $`M/D,\ z/(1+z)`$。若 $`Pz\le M`$，二者满足次序。否则严格凹性使最优点落在 $`t=u`$，其值由 $`t=\sqrt{Mz}/(\sqrt P+\sqrt{Mz})`$ 取得。两种情况均有 $`t\le1/2`$，所以两个界相同，得到 (1)。

特别地，

```math
 \boxed{D(1+z)-V(z)=(\sqrt{Pz}-\sqrt M)_+^2.} \qquad (4)
```

这是相对于传输上界的亏量。该上界也能直接得到，先在前两点间放维数 $`D`$ 的线，在后两点间放 $`\mathrm{diag}(1,2)`$，再在中点依行号选择保留哪些坐标。式 (4) 与几何值减局部值是不同的量。下一步将 [260](260-axis-band.md) 中同一整数列的有向差放入 $`Pz-M`$，检查所需的亏量和斜率精度。

[AxisGate.lean](../lean/AxisGate.lean) 严格通过 7 条有限声明，限标准三公理子集。核对轨道求和、模 2 配对抵消、维数换算、极值的次序及亏量和阈值代数。包含矩阵的构造、张量计算与熵极值为纸面证明，原题未证。
