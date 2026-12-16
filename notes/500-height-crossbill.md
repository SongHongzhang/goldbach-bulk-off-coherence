# 500 · 相离节点合并，近邻节点共向，逐轴复权也有锐界

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightCrossbill.lean)

沿 [499](499-height-pintail.md) 的逐轴旋转问题。取 [496](496-height-curlew.md) 的稀疏族好对，$`l`$ 个节点可任意给各轴单位相位，复权和为一，总变差 $`T`$。节点和权先于起始相位选定。证明在

```math
 1\le l\le \frac{2h}{5\log h},\qquad T\le H^{1/10}
```

内，单表取 $`A=h`$，两表差取 $`A=\eta h`$，两种实误差的单侧上确界分别满足

```math
 \boxed{\inf_L E_\pm\asymp A\,\lambda^l/l!.} \qquad (1)
```

上界由 [497](497-height-oystercatcher.md) 的共同旋转给出。这里将 499 下界中的指数损失全部去掉。还有一个必要条件。记

```math
 \rho_{ik}=\sum_{r\in I}p_r u_{ir}\overline{u_{kr}},
 \qquad \delta_{ik}=1-|\rho_{ik}|,\qquad p_r=2/(r\lambda).
```

若某一侧 $`E_\pm\le C A\lambda^l/l!`$，则存在节点 $`b`$ 使

```math
 \boxed{\max_i\delta_{ib}\ll_C 1/l.} \qquad (2)
```

即在按 $`p_r`$ 加权的平方距离下，每个节点单独乘一个相位后，都须接近同一个向量。以下处理 $`l`$ 充分大，有限个小 $`l`$ 用 499 第一项和 $`\delta\le1`$ 即可。

## 1. 每合并一对少用一次

对单位相位向量 $`u`$ 定义线性形式 $`L_x(u)=\sum_r p_r u_r x_r`$，代价取 $`\|x\|_\infty`$。单节点 $`u_i`$ 用 $`x=\overline{u_i}`$ 即可使 $`L_x(u_i)=1`$。若 $`\delta_{ik}>0`$，写 $`\rho=\rho_{ik}`$，取

```math
 x=\frac{(1-\rho)\overline{u_i}+
 (1-\overline\rho)\overline{u_k}}{1-|\rho|^2}.
```

则两节点同时取值一，代价至多 $`2/\delta_{ik}`$。选 $`q`$ 对互不相交的节点，余下用单节点。得到 $`m=l-q`$ 个形式，乘积 $`\prod_{a=1}^m(1-L_{x_a})`$ 在全部节点上为零。

沿用 499 的 $`G_j,D_j`$，$`D_j`$ 为多圆盘上对角的最大模。假设这些形式的代价上界均不小于一，乘积为 $`P`$。若每个非空子集对应的混合项在归一化后至多为 $`B D_j`$，展开消去乘积并用 499 式 (2) 得

```math
 1\le PB\sum_{j=1}^m\binom mj D_j
 \ll PB\left(\frac{E_\pm}A\frac{m!}{\lambda^m}
       +2^m T H^{-3/5}/A\right). \qquad (3)
```

这里仍用 [497 第 2 节](497-height-oystercatcher.md) 的阶乘匹配。下文选配对距离 $`\delta\ge K/l`$，$`K`$ 为充分大的固定常数。均有 $`P\le O_K(1)(2l/K)^q`$、$`B\le e^{2l}`$。所以 (3) 末项含 $`PB`$ 后至多为

```math
 H^{1/5+o(1)}H^{1/10-3/5+1/4}=o(1),
```

用到了 $`q\le l/2`$。从而

```math
 \frac{E_\pm}{A\lambda^l/l!}\gg \frac{(l/(2\lambda))^q}{PB} . \qquad (4)
```

## 2. 只有少数方向不同时的极化

如果一个混合项中除了 $`r`$ 个向量，其余 $`j-r`$ 个都是同一个单位球向量 $`x`$，则可用 $`e^{2r}D_j`$。在对角取

```math
 (1-r/j)x+j^{-1}\sum_{a=1}^r t_a y_a,\qquad |t_a|=1,\quad \|y_a\|_\infty\le1.
```

提取 $`t_1\cdots t_r`$，该混合项的乘数为

```math
 \frac{j!}{(j-r)!\,j^r}(1-r/j)^{j-r}\ge e^{-2r}.
```

零次幂取一。第一因子的对数是递减函数 $`\log(1-t/j)`$ 在 $`[0,r]`$ 上的左端点和，不小于积分 $`-r-(j-r)\log(1-r/j)\ge-r`$。第二因子的对数不小于 $`-r`$。若重复向量还各带一个标量，将这些标量计入代价即可。

## 3. 两种配对方案

固定 $`K`$ 使充分大时 $`K/(4\lambda e^4)>2`$。先对 $`\delta_{ik}\ge K/l`$ 的边取一个极大匹配。

若 $`q\ge l/4`$，各余点用自己的共轭。此时 $`P\le(2l/K)^q`$，由 499 的普通极化可用 $`B=e^m\le e^{4q}`$。由 (4) 得比值 $`\gg2^q`$，已经足够，且不可能以固定常数接近最优。

否则未匹配节点多于一半，任选其中 $`b`$。所有未匹配节点与它的 $`\delta`$ 小于 $`K/l`$。这里 $`\sqrt{2\delta_{ik}}`$ 是将一方乘整体单位相位后两向量的最小加权距离，满足三角不等式。现在放弃原匹配，**重新配对**。将每个 $`\delta_{ib}>4K/l`$ 的节点配给一个不同的原未匹配节点 $`k`$，有

```math
 \sqrt{\delta_{ik}}\ge\sqrt{\delta_{ib}}-\sqrt{K/l}>
 \tfrac12\sqrt{\delta_{ib}}.
```

仍用 $`q`$ 记新对数。其余所有单点改用 $`x_i=\overline{u_b}/\rho_{ib}`$。这些形式代价之积至多 $`(1-4K/l)^{-l}\le e^{8K}`$。每个混合项至多有 $`q`$ 个方向偏离共同向量，故可用 $`B=e^{2q}`$。由 (4)，

```math
 \frac{E_\pm}{A\lambda^l/l!}\gg
 e^{-8K}\prod_{(i,k)}\frac{l\delta_{ik}}{4\lambda e^2}.
```

每个因子都大于二。这既证明下界，也表明近最优时每一对都须有 $`\delta_{ik}\ll_C1/l`$，由刚才的三角不等式得到 (2)。

## 4. 结论边界

[495](495-height-noddy.md) 的好外部符号使实际评价误差改变至多 $`O(T/H)`$。由 Stirling 公式，所列范围内 $`A\lambda^l/l!\ge H^{-13/20-o(1)}`$，所以这一改动不影响两项结论。现在 [497 第 3 节](497-height-oystercatcher.md) 的精确阶乘判据在本篇范围内也适用于逐轴复权。

(2) 只给几何必要条件。若允许根据起始相位选择节点，或者只需一个起始相位成功，本篇的一致下界不能阻止这种选择。原题仍缺逐个中心的有向估计。

Lean 核验配对线性方程、代价、距离、归一化、阶乘节省和吸收。混合极化、匹配与整体估计为纸面证明。
