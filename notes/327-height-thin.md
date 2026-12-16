# 327 · 每个大素数只用一位

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightThin.lean)

沿用 [326](326-height-weight.md) 的 $`H,h,D,z,S,\Delta,A,B`$。把 $`Y`$ 改成 $`\sqrt n/H^K`$，其中 $`K`$ 固定且充分大。对 $`Y<p\le z`$ 的素数各取一位 $`a_p\in\{0,1\}`$，相互独立，$`\Pr(a_p=1)=(\log p)/D`$。所有和数与行共用这张表。令

```math
 X(d)=\mathbf1_{\exists p\mid d:\ a_p=1},\qquad
 F(w)=\sum_{q\in S} X(w-q).
```

只在有定义的素数上检验。则以趋于一的概率，

```math
 \boxed{\frac{J(n)}n=-\frac{2H^2}n\Delta F+
              \frac BD\Delta T-A+o(1).} \qquad (1)
```

这里把 326 的入选期望加倍。若要沿用原期望，只需将第一项的 2 改成 4。两点距离和二进尺度都取 1，整数对角元为 $`1+X(w-q)`$，按 [两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，局部值取指数就是 $`|S|-F(w)/2`$。

## 1. 小端的分布截点

在 326 第 3 节中把小模数上限也改为 $`Y`$。对 $`p^j\le Y`$ 用该节的 [Bombieri–Vinogradov 定理](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12)，取总误差 $`O(n/H^6)`$ 对应的 $`K`$，再乘至多 $`H`$ 的权。非单位类至多多出 $`O(YH^2)`$。对其余素数幂，

```math
 \sum_{p\le Y}\sum_{p^j>Y}p^{-j}\ll Y^{-1/2}.
```

对 $`p\le\sqrt Y`$ 每条尾和至多 $`2/Y`$，其余至多 $`2/p^2`$。真计数用 $`2n/p^j`$ 个倍数，主项用 $`1/\varphi(p^j)\le2/p^j`$，加权总代价 $`O(nH/\sqrt Y)`$。故 326 的小端公式仍成立。$`T(w)`$ 改用新截点，新增项之和甚至至多为 $`O(H/n^{1/h})`$，因为 $`\sum_{p\mid w}\log p\le D`$。不需要小端乘积矩在新截点成立。

## 2. 两次命中

每个 $`d=w-q`$ 至多有两个大于 $`Y`$ 的素因子，计重数。若保留 326 原期望，取维数 2，舍入的两个可能值为 0 和 1，故精确地至多绕一圈。维数 4、6 也满足 326 的上界 $`b/2+2\le b`$。下面证明维数 1 足够。

对每个 $`w`$，写两次命中所在的分母为 $`d=upp'`$，其中 $`Y<p\le p'`$，$`u\le 2H^{2K}`$。与 [225](225-thin-pair.md) 不同，这里另一端已是素数，无须回换筛权，但要允许小余因子 $`u`$。重复因子贡献至多

```math
 \sum_{u\le 2H^{2K}}\sqrt{2n/u}\ll_K\sqrt n H^K.
```

对不同因子，固定 $`u,p`$，记 $`R=2n/(up)\ge Y`$。若 $`(up,w)>1`$，素数 $`q=w-upp'`$ 必等于这个公因数，至多一个选择。所有这样的 $`(u,p)`$ 也至多有上述数量。否则对 $`p'\le R`$ 和 $`w-upp'`$ 用 [003 第 2 节](003-energy.md) 的双禁类上筛。筛至 $`R^{1/16}`$，$`q`$ 过小的例外至多 $`R^{1/16}`$。奇素数 $`\ell\nmid wup`$ 禁两类，整除 $`wup`$ 时禁一类。2 处只禁一类。故个数至多

```math
 \ll \frac{R}{H^2}
 \prod_{\substack{\ell\mid wup\\\ell>2}}\frac{\ell-1}{\ell-2}
 \ll \frac{Rh}{H^2}.
```

这里 $`wup\le 4n^2`$，乘积界同 003。由切比雪夫上界与分部求和，$`\sum_{Y<p\le\sqrt{2n}}1/p\ll_K h/H`$。再用 $`\sum_{u\le 2H^{2K}}1/u\ll_K h`$，得到逐个和数的总数

```math
 \ll_K nh^3/H^3=o(n/H^2). \qquad (2)
```

## 3. 共用同一位

写 $`c_p(w)=\sum_{q\in S}v_p(w-q)`$。由 (2)，把 $`F(w)`$ 换成 $`\sum_p c_p(w)a_p`$ 只多出 $`o(n/H^2)`$。这个和的期望为 $`D^{-1}\sum_q\log P(w-q)`$，方差至多

```math
 \sum_p c_p(w)^2\ll (n/Y)|S|,
```

因为最大项 $`\ll n/Y`$ 且总和至多 $`2|S|`$。用阈值 $`n/H^3`$ 的 Chebyshev 不等式和 $`O(H)`$ 个和数的并集界。按 326 第 3 节分解对数，由第 1 节得

```math
 \Delta F=(|S|/D)\Delta T-\Delta r+o(n/H^2),
```

从而得到 (1)。这里 $`r_w`$ 是补数为素数的行数。

还可先清掉所有整除非零和数差的候选素数。中心差及同指数的两移位差是 2 的幂。其余差的奇部为 $`2^i\pm1`$，只在 $`i\ge L-O_K(h)`$ 时才可能有大于 $`Y`$ 的素因子，每个奇部至多有一枚。对每个和数损失至多 $`O_K(nh/Y)`$ 行。清掉后，同一 $`q`$ 的不同和数不再共用任何候选位。不同 $`q`$ 仍可能共用，方差须按素数归组。

比较两个和数时，可以把两边都命中的行同时消去，因为 $`a-b=a(1-b)-(1-a)b`$。下一步把所有移位压成一张部分置换，检验这样消去公共部分后还需控制哪一侧的秩。

[HeightThin.lean](../lean/HeightThin.lean) 核验有限的整除、重数限制、读数及消去恒等式。分布、上筛、概率和整体归约为纸面证明。(1) 仍缺逐个充分大偶数、正比例选择上的右侧下界 $`-1/2304`$，原题未证。
