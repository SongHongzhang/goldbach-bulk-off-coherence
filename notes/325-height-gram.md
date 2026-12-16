# 325 · 外幂中的迹与两个不能单独丢掉的方向

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightGram.lean)

沿用 [324](324-height-sample.md) 的真素因子表。把一行的零一指示向量看作实列 $`u`$，非零时除以它的欧氏长度，零时保持零。记

```math
 G_c=\mathbb E_c\,uu^{\mathsf T},\qquad
 G_s=\mathbb E_s\,uu^{\mathsf T},\qquad D=G_c-G_s .
```

中心只随机选 $`q\in S`$，移位独立均匀选 $`(q,v)\in S\times V`$。这是有限平均，矩阵本身已经确定。两种预期的比较有不同的限制。

## 1. 外幂的首项

对 $`a=c,s`$ 令 $`\tau_a=\mathrm{tr}\,G_a`$，它等于对应的非空行比例，$`\tau_a=1-O(h/H)`$。若 $`u,u'`$ 独立同分布，则

```math
 \mathrm{tr}(G_a^2)=\mathbb E\langle u,u'\rangle^2
 \le\Pr\{\text{两行共享素数}\}\ll hH/Y
```

由 324 第 2 节即得。取 $`m=\lceil B\rceil\sim H`$，有

```math
 1-\binom m2\frac{\mathrm{tr}(G_a^2)}{\tau_a^2}
 \le \frac{m!\,\mathrm{tr}(\bigwedge^m G_a)}{\tau_a^m}
 \le 1 . \qquad (1)
```

事实上按特征值除以迹为概率，独立有放回抽取 $`m`$ 个特征值的下标，中项正是这些下标互异的概率。故由 324，

```math
 \log\left(m!\,\mathrm{tr}(\bigwedge^m G_a)\right)=\log P_a+o(1),\qquad
 J(n)/n=-B\,\mathrm{tr}\, D-A+o(1). \qquad (2)
```

更高阶的迹在这个精度上不提供额外主项。若希望直接把 $`G_c`$ 压到 $`G_s`$ 下方，就需要考察差的正部。

## 2. 两个大方向

写 $`D=D_+-D_-`$ 为实对称矩阵的正负谱分解，两部分均为半正定。对充分大的 $`X`$，在 $`[X,2X]`$ 中至少有 $`cX`$ 个偶数同时满足

```math
 |\mathrm{tr}\,D|\ll 1/H,\qquad
 \min(\mathrm{tr}\,D_+,\mathrm{tr}\,D_-)\gg h/H . \qquad (3)
```

令 $`U=(\log X)^{1/2}`$。只看 $`p\ge X/U`$ 的列，它们远大于 $`Y`$。一旦入选，$`w-q=ap`$，其中 $`3\le a\le3U`$，$`a`$ 奇且小于 $`Y`$，该行的单位向量就是 $`e_p`$。令 $`E_n`$ 为这些列中被中心命中的列的坐标投影。以下估计说明中心和移位不常命中相同的列。

### 中心的质量

记 $`W(n)`$ 为中心在此范围内的行数，故 $`\mathrm{tr}(E_nG_c)=W(n)/|S|`$。有

```math
 \sum_{X\le n\le2X,\ 2\mid n} W(n)\gg
 \frac{X^2\log U}{(\log X)^2}.
```

只要对每个奇数 $`3\le a\le U/2`$ 取 $`p\in[X/a,5X/(4a)]`$ 和 $`q\in[X/8,X/5]`$ 为素数，令 $`n=ap+q`$。此时 $`q\in S`$，$`p\le z`$，分解唯一。由素数定理计数再求调和和即得。

另一方面记 $`g(n)=n/\varphi(n)`$。由 [323 第 4 节](323-height-jump.md) 的双禁类上筛，逐个 $`a`$ 求和得到

```math
 W(n)\ll g(n) X\log U/(\log X)^2 .
```

利用 323 第 3 节的 $`g`$ 二次矩及同样的 Cauchy 论证，在正比例偶数上 $`W(n)\gg X\log U/(\log X)^2`$。

### 移位落在中心投影内的质量

记 $`W'(n)=|S|\mathrm{tr}(E_nG_s)`$，即移位落入这些列的平均行数。若两者共享，就有

```math
 n=ap+q,\quad n+t=bp+q',\qquad
 q'=q+(a-b)p+t,
```

其中 $`t=\pm2^j`$，$`3\le a,b\le3U`$。固定 $`p,a,b,t`$，差 $`d=(a-b)p+t`$ 不为零，因为 $`0<|t|\le\sqrt{2X}< p`$。由 [003](003-energy.md) 同样的两类上筛，$`q,q+d`$ 同为素数的个数至多 $`O(Xh/(\log X)^2)`$。此处 $`|d|\ll XU`$，所以 $`g(|d|)\ll h`$，小素数端点另付 $`O(X^{1/8})`$ 已吸收。对 $`p\le2X/a`$ 用素数计数上界，再对 $`a,b`$ 求和。全部可能的 $`t`$ 有 $`O(\log X)`$ 个，被移位平均的分母吸收。故

```math
 \sum_{X\le n\le2X,\ 2\mid n} W'(n)
 \ll \frac{X^2 Uh\log U}{(\log X)^3}
 =o\left(\frac{X^2\log U}{(\log X)^2}\right).
```

在这一节的区间估计中，$`H,h`$ 也可统一取在 $`X`$ 的值。

### 合并

删去 $`W'(n)`$ 大于中心下界一半的偶数，只损失 $`o(X)`$ 个。还可要求 $`g(n)+|V|^{-1}\sum_{v\in V}g(v)`$ 小于足够大的常数，并保留正比例，因为这个量在区间上的均值有界。对移位项只须扩展到全部可能的 $`t`$，每次平移后用 $`g`$ 的一阶矩。

此时对大端为素数的行用 003 保留 $`g(w)`$ 的上筛，加上 324 的光滑数误差，得 $`|\mathrm{tr}\,D|\ll1/H`$。另一方面

```math
 \mathrm{tr}\,D_+\ge\mathrm{tr}(E_nD)
 =\frac{W(n)-W'(n)}{|S|}\gg\frac hH .
```

再用迹之差即得 (3)。

## 3. 对比较方向的影响

若 $`G_c\le G_s+R`$ 且 $`R`$ 半正定，对 $`D`$ 的正谱空间取迹就得 $`\mathrm{tr}\,R\ge\mathrm{tr}\,D_+`$。反向同理。故允许 $`O(1/H)`$ 的正误差预算时，两个逐方向的矩阵序在 (3) 上都失败。将 $`D`$ 直接换成正部，乘上 $`B`$ 后也会损失至少常数乘 $`h`$。这没有排除重新分配列、换基后作比较，或保留有符号的迹。

[HeightGram.lean](../lean/HeightGram.lean) 严格核验七条有限声明，限标准三公理子集，涉及不交支撑、矩界、共用标签的非零偏移、压缩和正负部分的代数。外幂、筛估计和密度合成为纸面证明。下一步给真素因子按大小赋权，在固定尺度上估计全部合数行的残余。原题未证。
