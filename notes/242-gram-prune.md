# 242 · 所有和数共用除数列，解开最小平方和的系数限制

2026-12-16 · [题面](../README.md) · [Lean](../lean/GramPrune.lean)

[241](241-axis-cap.md) 的最小平方和要求每个系数绝对值不超过 2。直接去掉这个条件，逐元绝对误差不再够用。下面在删去少量列后给出相对二次型估计。删除按调和质量计算，所有和数共用同一张清单。

沿用该篇 $`D=\sqrt T,\mathcal I,M,K,L_w`$。记 $`X=n/H^{40}`$。取所有 $`x+y=w`$ 且 $`X< x,y\le n`$ 的行，要求

- $`y`$ 是素数；
- $`x`$ 是粗合数。

这里对 $`x`$ 不再删平方因子或除数带。存在含 1、对取除数封闭的 $`\mathcal J\subset\mathcal I`$，使得对任意固定 $`A`$ 有

```math
 \sum_{d\in\mathcal I\setminus\mathcal J}\frac1d\ll_A h^{-A}.
```

用 $`u_d(x)`$ 为列，$`d\in\mathcal J`$，得整数矩阵 $`V_w=[\mathbf1,W_w]`$。$`W_w`$ 去掉常数列。则对全部和数同时有

```math
 \boxed{\frac{H^2}n
  \frac{\det(V_w^\top V_w)}{\det(W_w^\top W_w)}
 =\frac{H^2}n\min_{a_1=1}\|V_wa\|_2^2
 =s_w K-R_w+\mathcal E=L_w+\mathcal E.}\qquad (1)
```

这里 $`\mathcal E`$ 小于任意固定 $`h`$ 负幂，极小化在实数上进行。分母严格为正，分子允许为零。两矩阵的行条件只涉及一个素数和一个合数。

## 1. 先加回第一端素数

暂把 $`x`$ 扩到全部粗数，列取全部 $`\mathcal I`$，记矩阵为 $`U_w`$，写

```math
 E_{de}(w)=\frac{H^2}{n}(U_w^\top U_w)_{de}
   -\frac{s_w M}{[d,e]},\qquad R_{de}=\max_w |E_{de}(w)|.
```

其中 $`[d,e]`$ 是最小公倍数。对任意固定 $`j`$，

```math
 \sum_{d,e\in\mathcal I}\tau(d)^j\tau(e)^j R_{de}=\mathcal E.\qquad (2)
```

说明为何可以把最大值放到求和号内。固定 $`l=[d,e]\le T`$，产生同一 $`l`$ 的组合至多 $`\tau(l)^2`$。在 [233 第 1 节](233-pair-mean.md) 的素数对粗数计算中保留共同端点限制。$`y`$ 的范围是一个区间，展开 [224 第 2 节](224-smooth-blocks.md) 的小素数筛后，模数为 $`bl\le\sqrt n Z^{-(\log v)/2}`$，其中 $`b`$ 只含不超过 $`Z`$ 的素数。

1. 单位类的分布误差用带端点、余类最大值的 Bombieri–Vinogradov 估计。$`b,l`$ 分解唯一，分组误差项的重数至多损失对数幂。固定次除数权同 [016 第 5 节](016-paired.md) 处理。此项可任取 $`H`$ 负幂节省。
2. 若模数与 $`w`$ 不互素，区间内素数不可能落入该类。保留 $`(l,w)=1`$ 时小素数筛给出的密度为 $`s_w V(1+O((1+v)/Z))`$，另有相对误差 $`O_B(v^{-B})`$。该误差逐 $`l`$ 以 $`O_B(h M v^{-B}/l)`$ 控制，先取最大仍可累加。长度和对数权带来 $`O(h/H)`$ 相对误差，$`1/\varphi(l)`$ 换到 $`1/l`$ 的相对误差为 $`O(v/Z)`$。
3. 补回某个 $`w`$ 不互素的粗 $`l`$ 时，只须对整除任一和数的 $`p>Z`$ 求倒数和，至多 $`O(Hv/Z)`$。其余粗因子的除数加权调和和为 $`v^{O_j(1)}`$。

这证明 (2)。只对各和数分别有 $`\mathcal E`$，再直接相加会损失 $`O(H)`$ 倍，不能替代这一步。

## 2. 删列以后约束任意系数

令 $`r_d=\sum_e R_{de}`$，$`\epsilon=(\sum_d\tau(d)r_d)^{1/2}`$。删去所有满足

```math
 r_d>\epsilon/(d\tau(d))
```

的下标及其倍数。若 $`\epsilon=0`$ 则无需删除。直接求和可知原坏下标的倒数和至多 $`\epsilon`$，故最终删除的倒数和至多 $`v^{O(1)}\epsilon=\mathcal E`$，充分大时保留 1。对保留列的任意实系数，矩阵对称性给出

```math
 \left|\sum_{d,e} a_d E_{de}(w)a_e\right|
 \le\sum_d r_d a_d^2
 \le\epsilon\sum_d\frac{a_d^2}{d\tau(d)}.\qquad (3)
```

令 $`B_a=\sum_{d\in\mathcal J}a_du_d`$。在独立模型的未归一化正交基 $`b_l=\prod_{p\mid l}(p u_p-1)`$ 上写 $`B_a=\sum_l c_l b_l`$。对取除数封闭保证这里只需 $`l\in\mathcal J`$，且

```math
 a_d=d\sum_{d\mid l}\mu(l/d)c_l,\qquad
 \mathbb E B_a^2=\sum_l\varphi(l)c_l^2 .
```

由 $`\sum_{d\mid l,\ l\in\mathcal J}1/\varphi(l)\ll v/d`$（固定 $`d`$，对 $`l`$ 求和）和 Cauchy，

```math
 \sum_d\frac{a_d^2}{d\tau(d)}
 \ll v\sum_l\varphi(l)c_l^2\sum_{d\mid l}\frac1{\tau(d)}
 \ll v\sum_l\varphi(l)c_l^2\tau(l).
```

要避免最后的除数损失，可在 Cauchy **之前**把 $`\tau(l/d)`$ 放在倒数和一侧。具体地，

```math
 \left(\sum_{d\mid l}\mu(l/d)c_l\right)^2
 \le\left(\sum_{d\mid l}\frac{\tau(l/d)}{\varphi(l)}\right)
     \left(\sum_{d\mid l}\frac{\varphi(l)c_l^2}{\tau(l/d)}\right).
```

第一括号 $`\ll v^{O(1)}/d`$，而对平方自由 $`l`$ 有 $`\sum_{d\mid l}1/(\tau(d)\tau(l/d))=1`$。故 (3) 至多为 $`\mathcal E\,\mathbb E B_a^2`$，无需对最大除数个数作假设。

## 3. 只在一个方向扣除素数对

现在取 $`a_1=1`$。由上节，相应的全粗二次型介于 $`(s_wM\pm\mathcal E)\mathbb E B_a^2`$。独立二次型的最小值由 241 的正交配方给出，为 $`1/\sum_{d\in\mathcal J}1/\varphi(d)`$。删列只改变该分母 $`\mathcal E`$。所以全粗最小值在 $`H^2/n`$ 归一化后为 $`s_wK+\mathcal E`$。

第一端若为素数，行只有常数列为 1。因此删去这些行从每个二次型减去同一数，归一化为 $`R_w+\mathcal E`$。此处两端取常权 $`H`$，换回对数权用保留区间上的相对误差 $`O(h/H)`$ 和全粗质量 $`O(hv)`$，短端点直接按长度处理。若 $`a_1=0`$，则删行完全没有影响。第 2 节的相对界与正交基的可逆性说明 $`W_w^\top W_w`$ 正定。

到这里可以完成平方，最小值是 $`V_w^\top V_w`$ 对右下块 $`W_w^\top W_w`$ 的 Schur 补。用分块行列式公式得 (1)。由 Cauchy–Binet，分子与分母也分别是列外积的欧氏范数平方。由此可在 [241 式 (4)](241-axis-cap.md) 直接替换各个 $`L_w`$。下一步检验如何把全部和数的外积放到同一底空间中，保留需要的方向。

[GramPrune.lean](../lean/GramPrune.lean) 严格通过 5 条有限声明，限标准三公理的子集。包括删列计费、对称行和界、相对下界、分块行列式商与相减。分布、筛估计、任意系数的正交控制和渐近合并仍是纸面推导，原题待证。
