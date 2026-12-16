# 355 · 四点交叉划分突破原行列式界

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightBraid.lean)

[354](354-height-star.md) 的一侧换基条件不能直接去掉。最小的试验取四个二元指标，按 $`ij\mid kl`$ 写成 $`I+2E_{01}\otimes E_{01}`$。它是上三角幺模阵。按 $`ik\mid jl`$ 看，单位阵变成对角指标对之间的全 1 块，另一项在行、列均为 $`01`$ 处。非零 Smith 因子为 1、2。把同一侧的两腿放在一起，两组相距 1，则 2 处损失严格为正。按[位置连续性](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L277-L305)，分开足够小时仍为正。

下面改造这个例子。要同时处理所有素数，就需要控制分开后新出现的损失。

## 1. 让交叉矩阵也满秩

给定 $`R`$ 阶非奇异整数矩阵 $`Y`$。令 $`s=2R`$，用 $`s`$ 阶块组成

```math
 W=\begin{pmatrix}0&I\\ I&Y\end{pmatrix},\qquad
 B=\begin{pmatrix}I&I\\ I&W\end{pmatrix}.
```

四个块分别幺模。事实上 $`W`$ 把 $`(x,y)`$ 送到 $`(y,x+Yy)`$。整消元先将 $`B`$ 化为 $`I_s\oplus(W-I_s)`$，再将 $`W-I_s`$ 的第一块行加到第二块行，上下块行变成 $`(-I,I)`$ 和 $`(0,Y)`$。所以

```math
 B\ \sim_{\mathbb Z}\ I_{3R}\oplus Y.
```

取 $`i,l,i',l'\in\{0,1\}`$，$`u,v`$ 各有 $`s`$ 个取值，记 $`k=(i',u),\ j=(l',v)`$。定义

```math
 T_{ijkl}=\mathbf1_{i=i'}\mathbf1_{l=l'}(B_{il})_{uv}.
```

原划分 $`ij\mid kl`$ 按两个标记重排后是各块转置的直和，行列式绝对值为 1。交叉划分 $`ik\mid jl`$ 删去零行、零列后就是 $`B`$。若 $`Y`$ 仅含零与正负一，整个四腿张量也如此。

## 2. 两次向相反方向移动

将 $`i,k,j,l`$ 依次放在直线上的 $`-a,0,1,1+b`$，其中 $`a,b>0`$。写 $`t=a+b`$，$`q=2s`$。以下只要求交叉矩阵 $`B`$ 满秩。记它在两点距离 $`d`$ 时的损失为

```math
 L_p(d)=d\log\frac{q}{\sum_{\nu=1}^q p^{-\lambda e_\nu/d}},
 \qquad e_\nu=v_p(d_\nu).
```

这里 $`d_\nu`$ 是 Smith 因子。这用到[两点公式和泛函规则](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L163-L265)。把两条外腿移到相邻的内点，代价至多 $`t\log 2`$。反过来，在内点先分别作整映射 $`e_{i',u}\mapsto e_u`$ 与 $`e_{l',v}\mapsto e_v`$。两枚标记在外点各有一份，故只将余下的 $`u,v`$ 移到外端，就能在距离 $`1+t`$ 恢复完整的 $`B`$。代价只有 $`t\log s`$。于是几何值上下界相等，

```math
 H(T)=\log q+t\log 2=(1+t)\log q-t\log s .
```

局部值的上、下界分别要减去 $`L_p(1),L_p(1+t)`$。又因 $`e_\nu\ge0`$，增加距离会增大分母中的每项。故任一相应的局部泛函都满足

```math
 \boxed{L_p(1)\le H(T)-P_\lambda(T)\le L_p(1+t)\le(1+t)L_p(1).} \qquad (1)
```

特别地，$`p\nmid\det Y`$ 时四点损失严格为零。任取 $`|\det Y|>1`$，每个整除它的素数都给出严格正损失，与原划分的行列式界冲突。这个例子对任意正外间距都成立。

## 3. 总损失的周期位置

取 [353](353-height-circuit.md) 的 $`Y,Y_0`$，记各自的阶数为 $`R`$。在 [352](352-height-total.md) 选择行号时将单位块预先扩大 $`3R`$，也就是在该文的分母与放大系数中用 $`q=4R`$ 作总阶数。$`R`$ 只由位宽、槽数和递推长度决定。这次令 $`G=10^4r^2q`$。

记 $`\mathcal L`$ 为所有有限处损失的期望之和。只有 $`p\mid P`$ 可能有损失，至多 $`m`$ 个。交叉矩阵至少四分之三的 Smith 因子为单位，故每个 $`L_p(1)\le\log(4/3)`$。令 $`t=1/(m^2G)`$，两段外间距可各取一半。对照张量记为 $`T_0`$。由 (1)，两个输入各自的四点总损失比交叉矩阵总损失多出 $`0`$ 到 $`tm\log(4/3)`$ 之间的量。因此

```math
 \left| G(\mathcal L(T)-\mathcal L(T_0))-
 G(\mathcal L(B)-\mathcal L(B_0))\right|
 \le\frac{\log(4/3)}m=o(1).
```

所以逐充分大偶数证明

```math
 \boxed{\left\|G(\mathcal L(T)-\mathcal L(T_0))\right\|_{\mathbb R/\mathbb Z}
 \ge1/256} \qquad (2)
```

就够了。若原题沿无界偶数列失败，左端沿该列至多 $`1/512+o(1)`$，见 352 第 3 节。原划分的幺模性没有给出 (2)。交叉划分的行列式仍然固定，(1) 又给出共同上界。下一步检验中间距离固定为 1 时，(1) 的左端能否对任意外间距取等。

[HeightBraid.lean](../lean/HeightBraid.lean) 严格核验十条有限声明，包括块消元恒等式、上下界合并与归一化误差。四腿构造、泛函比较与渐近推论为纸面证明。原题未证。
