# 499 · 逐轴复权的张量矩，平方范数比直接极化少损失

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightPintail.lean)

沿 [498](498-height-waxwing.md) 使用逐轴旋转 $`u_i`$，允许复权 $`\sum_i w_i=1`$，记 $`T=\sum_i|w_i|`$。对 [496](496-height-curlew.md) 的好对，令 $`1\le l=o(h),\ T\le H^{1/10}`$。在 [497](497-height-oystercatcher.md) 的两个问题中分别有

```math
 \boxed{ E_\pm\gg A\frac{\lambda^l}{l!}
 \max\left\{\exp(-l),\ \frac{\exp(-2\sqrt{\lambda l})}{T}\right\}.} \qquad (1)
```

第一项来自极化，第二项来自张量平方。$`A=h`$ 或 $`\eta h`$，对应单表或两表差。实际外部符号评价允许再减 $`O(T/H)`$。这个范围包含所有固定总变差，也允许总变差随中心增长。尚未消去与等距根上界之间的全部损失。

## 1. 从对角读数到混合项

置 $`p_r=2/(r\lambda)`$，$`r\in I`$。定义对称复多线性形式

```math
 G_j(x_1,\ldots,x_j)=\sum_i w_i
 \prod_{k=1}^j\left(\sum_{r\in I}p_r u_{ir}x_{kr}\right).
```

记 $`D_j`$ 为对角 $`|G_j(x,\ldots,x)|`$ 在单位多圆盘内的上界最小值。逐轴最大模原理可将其取在环面上。沿每个 $`wx`$ 的单位圆取正频率系数，由 [497 第 2 节](497-height-oystercatcher.md) 的单侧估计和 496 的系数误差，有

```math
 D_j\ll\frac{E_\pm}A\frac{j!}{\lambda^j}
       +\frac{TH^{-3/5}}A,\qquad 1\le j\le l. \qquad (2)
```

记 $`U_j`$ 为各变量可独立取单位多圆盘中向量时的上确界。对每个 $`u_i`$，有

```math
 \prod_{k=1}^l\left(1-\sum_r p_r u_{ir}\overline{u_{kr}}\right)=0.
```

第 $`i`$ 个因子为零。按 $`w_i`$ 求和并展开即得 $`1\le\sum_{j=1}^l\binom lj U_j`$。在对角代入 $`x=j^{-1}\sum_k t_k x_k`$，$`|t_k|=1`$，提取 $`t_1\cdots t_j`$ 的系数得到 $`U_j\le(j^j/j!)D_j\le e^j D_j`$。将 (2) 代入，误差至多为

```math
 O((1+e)^l T H^{-3/5}/A)=o(1).
```

其余部分沿 497 的阶乘恒等式，用 $`e^j\le e^l`$，得到第一项。

## 2. 对同一批向量作平方

取 $`v_i=(\sqrt{p_r}u_{ir})_r`$，它们的 Euclidean 范数为一。令

```math
 M_j=\sum_i w_i v_i^{\otimes j}.
```

将每个 $`x_k`$ 的坐标按 $`\sqrt{p_r}`$ 缩放得到范数至多一的向量，所以 $`U_j\le\|M_j\|`$。在 Hermitian 内积中展开平方，

```math
 \|M_j\|^2=\sum_i \overline{w_i}\,
 G_j(\overline{u_i},\ldots,\overline{u_i})\le T D_j .
```

这个平方保留节点间的全部复内积。故再用 (2)，

```math
 1\ll\sqrt{\frac{TE_\pm}A}
 \sum_{j=1}^l\binom lj\sqrt{j!/\lambda^j}
 + 2^l T H^{-3/10}/\sqrt A .
```

第二项为 $`o(1)`$。写 $`r=l-j`$，第一项中的和除以 $`\sqrt{l!/\lambda^l}`$ 后为

```math
 \sum_{r=0}^{l-1}\frac{\lambda^{r/2}}{r!}
 \sqrt{\frac{l!}{(l-r)!}}\le\exp(\sqrt{\lambda l}).
```

这给出 (1) 的另一项。外部符号版本直接用 [495 式 (1)](495-height-noddy.md) 和总变差。

## 3. 门槛的精度

即使只用第一项，$`l`$ 的指数损失也低于阶乘的对数主项 $`l\log l`$。因此 497 的两个首阶临界位置都不变。总变差有界时，第二项将对数损失降到 $`O(\sqrt l)`$。还不能据此说 497 的精确阶乘判据对逐轴复权成立。

下一步检查何种节点几何能接近最优。如果两节点能用同一低范数线性形式取值一，消去乘积便能少用一次，需核省下的阶乘与新增范数的交换条件。

Lean 核验乘积消失、平方展开、阶乘、根号与转移。对角提取、张量估计和渐近为纸面证明。
