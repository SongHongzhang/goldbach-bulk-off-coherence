# 200 · 和数张量的局部值与乘积覆盖

2026-12-16 · [题面](../README.md) · [矩阵判据](199-rank-fold.md) · [Lean](../lean/SumPivot.lean)

增加一个指标记录两端之和，允许每条边使用不同的整数系数。下面计算三个共线点上的局部值。证明用 OpenAI 12 月 14 日稿的[泛函公理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L123-L191)、[矩阵和传输公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L305)、[放置的联合凸性](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L837-L846)。计算对每个满足条件的泛函单独成立，不需要在不同素数处取平均。第 5 节再与[同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L239)对照。

## 1. 公式

给有限有序集 $`I,J`$ 和有限颜色集 $`W`$。非空三元组集 $`E\subset I\times W\times J`$ 满足一个次序条件。每个颜色 $`w`$ 给出从部分列到部分行的严格反序双射。特别地，可以取整数行列和 $`w=i+j`$，也可以另加只含一条边的颜色。给每条边 $`e=(i,w,j)`$ 非零整数 $`c_e`$。三个指标依次放在直线上的 $`0,t,1`$，其中 $`0 < t < 1`$。置

```math
 T=\sum_{(i,w,j)\in E} c_{iwj}\,e_i\otimes e_w\otimes e_j,\qquad
 \alpha_e=|c_e|_\ell^\lambda,\quad \lambda>0.
```

写 $`\mathcal H`$ 为自然对数熵，$`\pi,\rho`$ 为边分布 $`\mu`$ 的行、列边际。则素数 $`\ell`$ 处的局部值满足

```math
 \boxed{\displaystyle P(T)=\max_{\mu}
 \left(t\mathcal H(\pi)+(1-t)\mathcal H(\rho)+
                 \sum_e\mu_e\log\alpha_e\right).}\qquad (1)
```

几何值 $`G(T)`$ 就是把每个 $`\alpha_e`$ 换成 1 所得的值。颜色限制了有哪些联合分布，公式中没有第三个熵项。

## 2. 最小赋值的支撑

固定原张量。取 $`m`$ 次张量积，把行词按字母出现次数分组，列词也如此。以这两项记录投影成块，颜色词不投影。取任一非空块，设行、列数为 $`a,b`$。提出所有系数的公共因子 $`\ell^k`$，其中 $`k`$ 是块内最小赋值。所得整块记为 $`B`$。模 $`\ell`$ 后恰好留下取到最小值的边。同步置换词的位置保持赋值，在行词上和列词上分别传递，故留下的带色二部图两侧各自正则，度数均为正。平行边按颜色计。

取字典序，同色仍为反序部分置换，因为首个不同的字母在另一个词的同一位置也首次不同。令 $`A_w`$ 表示剩下的各颜色词的加权矩阵，权在 $`\mathbb F_\ell`$ 中非零。对任意列子空间 $`U`$，有

```math
 b\dim\left(\sum_w A_w U\right)\ge a\dim U.\qquad (2)
```

取一组阶梯基，主元为最小非零列。若主元属于某颜色的定义域，该基向量的像以对应行作为**最大**非零行。其他非零列或被删掉，或落在更小的行。对主元集合的每个不同邻点取这样一个像，首项不同使它们线性无关。若行度和列度分别为 $`d_1,d_2`$，则 $`ad_1=bd_2`$，邻点数乘 $`d_1`$ 至少为 $`d_2\dim U`$。即得 (2)。

## 3. 矩形收缩

取正整数 $`K`$ 足够大，令 $`d=aK-b-1>0`$。加两条恒等张量，分别连接 $`0,t`$ 与 $`t,1`$，维数分别为 $`bK,d`$。在中点收缩，可以得到模 $`\ell`$ 矩阵

```math
 M=\sum_w A_w\otimes B_w,
 \qquad B_w\in\mathbb F_\ell^{bK\times d}.
```

独立均匀选各 $`B_w`$。固定非零输入 $`X\in\mathbb F_\ell^{b\times d}`$，其列空间为 $`U`$，维数为 $`r`$。输出 $`\sum_w A_w X B_w^{\mathsf T}`$ 的 $`bK`$ 列独立且均匀分布在 $`\sum_w A_w U`$，因为每列都是独立均匀系数经同一满射的像。按 (2)，输出全零的概率至多为 $`\ell^{-aKr}`$。维数为 $`r`$ 的子空间不超过 $`\ell^{br}`$ 个，每个空间至多对应 $`\ell^{dr}`$ 个输入。故

```math
 \mathbb E\bigl(|\ker M|-1\bigr)
 \le \sum_{r=1}^b\ell^{(b+d-aK)r}
 =\sum_{r=1}^b\ell^{-r} < 1 .
```

因此存在满列秩收缩。把收缩系数提升到整数并作用在原来的 $`B`$ 上，所得矩阵有一个 $`bd`$ 阶子式为局部单位。矩阵公式和整映射单调性给出

```math
 P(B)\ge\log(bd)-t\log(bK)-(1-t)\log d
 =t\log(d/K)+(1-t)\log b .
```

令 $`K`$ 趋于无穷。反过来把中间指标先后放在 0 和 1，所得整矩阵的秩分别至多为 $`b,a`$，局部值至多为相应的对数。由凸性得到完全相等的上界。对于几何值，可以任选不整除任何原系数的素数做同一收缩，非零子式已经足够。

把 $`\ell^k`$ 放回，块值是 $`t\log a+(1-t)\log b-\lambda k\log\ell`$。块投影给下界，普通和界给上界，两者与最大块值的差至多是块数的对数。块数至多为 $`(m+1)^{|I|+|J|}`$。除以 $`m`$，多项式系数的对数给出两个边际熵，误差 $`O_E(\log(m+1)/m)`$。每个联合经验分布都由一个边词实现，块内选择最小赋值正好最大化最后一项。用乘法公理及经验分布的稠密性得到 (1)。两个极限依次取，收缩时块大小固定。

## 4. 乘积覆盖

对正变量，(1) 的对偶为

```math
 e^{P(T)}=\min\left\{t\sum_i y_i+(1-t)\sum_j z_j:
                   y_i^t z_j^{1-t}\ge\alpha_{iwj}\right\}.\qquad (3)
```

先删除孤点，或在孤点允许取零。把约束取对数后以 $`\mu`$ 平均，利用相对熵非负，再用加权算术几何平均即得一个方向。最优分布的两个边际在非孤点都为正。否则掺入质量 $`\varepsilon`$ 的一条相邻边，新增熵有正的 $`\varepsilon\log(1/\varepsilon)`$ 项，其余损失至多线性。向任一单边分布求方向导数，得

```math
 \log\alpha_{iwj}-t\log\pi_i-(1-t)\log\rho_j\le P(T).
```

以最优分布平均取等。取 $`y=e^{P(T)}\pi,z=e^{P(T)}\rho`$ 即达下界。若左右同集，权和支撑对称且 $`t=1/2`$，最优分布可以对称化，于是只需最小化 $`\sum_i y_i`$，约束为 $`y_i y_j\ge\alpha_e^2`$。

## 5. 用总高度会损失多少

取几何最优边分布 $`\mu^*`$ 作所有有限处的共同试验。不管怎么分配系数的素因子，均有

```math
 \sum_\ell \frac{G(T)-P_{\ell,\lambda}(T)}{\lambda}
 \le \sum_e\mu_e^*\log |c_e|
 \le \log\|T\|_{\rm F}-\tfrac12\mathcal H(\mu^*)
 \le \log\|T\|_{\rm F}-\tfrac12 G(T).\qquad (4)
```

第一步用整数的素因子分解，第二步用 $`\mu^*`$ 对归一化平方系数的相对熵，第三步用联合熵不小于边际熵。对这一类张量，直接比较总高度会留下至少半个几何值的余量。

具体取 [183 第 4 节](183-local-smith.md) 的对称图，中心系数 $`N`$，移位系数 $`-1`$，中点取 $`1/2`$。几何最优分布取对称。在有质量的边上 $`\pi_i\pi_j=e^{-2G}`$，故每条有向边的质量至多为 $`e^{-G}`$。在该节的好中心上，均匀取移位有向边给出的边际满足 $`\sum\pi_i^2=O(1/s)`$，由熵的下界得 $`G\ge\log s-O(1)`$。由 (4) 的第一步，若中心有 $`r`$ 条有向边，则总损失除以尺度至多为

```math
 r e^{-G}\log N\ll h^2/H=o(1),
 \qquad H=\log n,\quad h=\log H .
```

这里用到二元上筛 $`r\ll nh/H^2`$ 和 $`s\asymp n/H`$。该例的中心系数即使随移位数增大，也不能让这一总损失保持常数量级。这个限制只针对直接套用总高度。下一步用自环设定各点的下限，比较两次改权的局部值，保留方向。

[SumPivot.lean](../lean/SumPivot.lean) 在 [009](009-marks.md) 的严格环境通过 7 条有限声明，公理在标准三公理范围内。核验反射首项、三角独立性、数边和维数的算术、几何级数及收缩代价。随机收缩、类型极限、对偶及其应用是纸面论证。尚未得到原题逐偶数下界。
