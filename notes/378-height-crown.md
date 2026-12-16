# 378 · 只在完全分裂的素数上比较两份标量

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightCrown.lean)

[377](377-height-trace.md) 的单个共轭有时给出固定大小的偏差。这里保留全部嵌入，把方向放到两份代数整数的有限处损失之差。尺度固定为 1，可以事先指定一个任意大的二幂，使所有出现的素数都在该模数的 1 类中。

## 1. 把实系数换成整数

沿用 377 的 $`H,q,M,\chi,F,C,B_w,f`$，令 $`\zeta=\chi(5)`$，$`E=\mathbb Q(\zeta+\zeta^{-1})`$。把 $`C+\Delta B_w(F,F)`$ 写成 $`\sum_{j=0}^{M-1}b_j\zeta^j`$，按根单位指数合并，常数项计入 $`b_0`$，零权略去。各系数是实数，由 [003](003-energy.md) 的主弧能量及配对总数有 $`\sum_j |b_j|\ll H^2`$。

取不小于 $`MH^8`$ 的二幂 $`D`$。各 $`r_j`$ 为最接近 $`Db_j/2`$ 的整数之一，置

```math
 X=1+\sum_j r_j(\zeta^j+\zeta^{-j})\in\mathcal O_E,
 \qquad u_\sigma=\sigma X/D .
```

每个实嵌入误差至多 $`(1+M)/D`$。在 2 上的任一剩余域中，$`\zeta`$ 约化为 1，因此 $`X`$ 约化为 1。由 377 的共轭平均，

```math
 \max_\sigma |u_\sigma|\ll H^2,\qquad
 \mathbb E_\sigma u_\sigma=f+O(H^{-7}).
```

此处期望取遍 $`E`$ 的嵌入。共轭只在两端配对完成后才取。

## 2. 两个相反的偏移

任取二幂 $`K\ge M`$，令 $`T=KD`$，构造全正代数整数

```math
 A_\pm=(T\pm X)^K+T^K .
```

按 OpenAI 12 月 14 日稿的[标量规则及处的权重](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L173-L239)，尺度 1 的标量总损失为

```math
 \mathcal L(A)=-\sum_{p}\sum_{v\mid p}
 \frac{[E_v:\mathbb Q_p]}{[E:\mathbb Q]}\log |A|_v
 =\mathbb E_\sigma\log|\sigma A|.
```

等号直接来自乘积公式。这里没有把一般张量的高度上界当作等式。对每个 $`u=u_\sigma`$，写 $`a=K\log(1+u/K),\ b=K\log(1-u/K)`$。两者之和非正。因 $`\log(1+e^a)-\log(1+e^{-a})=a`$ 及单调性，

```math
 a\le\log(1+e^a)-\log(1+e^b)\le-b.
```

充分大时 $`|u|/K\le1/2`$，两端均与 $`u`$ 相差至多 $`2u^2/K`$。中间正是该嵌入两份对数之差。因此一致于上述 $`K,D`$，

```math
 \mathcal L(A_+)-\mathcal L(A_-)=f+O(H^{-7}+H^4/K). \qquad (1)
```

## 3. 为什么只剩一个素数余类

2 处两项均为单位。若奇素数 $`p`$ 上有素理想整除某个 $`A_\pm`$，因 $`T`$ 可逆，剩余域中 $`1\pm X/T`$ 的 $`K`$ 次幂为 $`-1`$，故其阶恰为 $`2K`$。

令 $`l`$ 是使 $`p^l\equiv\pm1\bmod M`$ 的最小正整数。它是 2 的幂，因为模 $`M`$ 的单位群阶是 2 的幂。把约化取到含 $`\zeta`$ 的剩余域中。由于 $`X`$ 在反演下不变，$`l`$ 次 Frobenius 固定 $`X`$，从而

```math
 2K\mid p^l-1 .
```

若 $`l>1`$，则 $`y=p^{l/2}`$ 满足 $`y^2\equiv1\bmod 2M`$。由 $`y-1,y+1`$ 之一只含一个 2，必有 $`y\equiv\pm1\bmod M`$，与最小性矛盾。故 $`l=1`$，$`p\equiv1\bmod 2K`$。这些素数在 $`E`$ 中完全分裂，因为所有 $`M`$ 次单位根都在素域且互异。

记 $`v_{\mathfrak p}`$ 为整数阶数。由 (1) 和 376 的失败余量，下面的条件足够推出题面。对每个充分大的偶数，只须有一组允许的 $`K,D`$ 使

```math
 \sum_{p\equiv1\bmod 2K}(\log p)
 \sum_{\mathfrak p\mid p}
 \big(v_{\mathfrak p}(A_+)-v_{\mathfrak p}(A_-)\big)\ge0 . \qquad (2)
```

这里先固定 $`n`$ 再选 $`K`$，甚至可要求 $`2K>n`$。改变 $`K`$ 也会改变两个代数整数。素数支撑变稀不能直接控制这两个和的大小或差的方向。下一步将幂和拆成高阶根单位的一次因子，核对嵌入之间的相关性是否允许只比较一对。

Lean 验证了二幂整除降阶、域上的幂关系、对数误差和对数差夹逼等有限步骤。数域、分裂与极限合成为纸面论证。式 (2) 未证。
