# 427 · 共用一个对角尺度，使背景项与目标变化同阶

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightGannet.lean)

[426](426-height-quail.md) 中，改变中心配对数 $`n/H^2`$ 量级，局部值的指数只发生相对 $`1/H`$ 量级的变化，原因是大量未配对坐标也各贡献 $`1/5`$。改用同一对角尺度后可去掉这项损失。以下仍只取素数 5、尺度和距离均为一。

## 1. 中心用更深的整除

沿用 426 的 $`C,A_i,c,k,r,d,H,N,B`$。取固定整数 $`D\ge10`$，取整数 $`b`$ 使得 $`R=5^b`$ 刚好达到或超过 $`DN`$，即 $`DN\le R<5DN`$。记

```math
 U_R(Z)=\begin{pmatrix}R I&Z\\0&R I\end{pmatrix},\qquad
 g=(1-1/R)^2,\quad u=16/5.
```

中心矩形表是部分匹配，所以独立置换两组坐标，得到 $`c`$ 个上三角二阶块，其余是标量 $`R`$。二阶块的上角非对角元是 1，Smith 因子为 $`1,R^2`$。由 [12 月 14 日稿两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，

```math
 e^{P_1(U_R(C))}=d/R+g c.
```

各移位组保留 426 的模 5 秩计算，令

```math
 V_i=U_R((R/5)A_i)=(R/5)U_5(A_i),\qquad
 e^{P_1(V_i)}=2d/R+(u/R)(d-r_i).
```

两项中的 $`d/R`$ 已是 $`n/H^2`$ 量级。对一般零一矩阵不能直接把中心的 Smith 指数照搬过去，故这里保留 $`R/5`$。

## 2. 移位系数与余量

取

```math
 a=\left\lfloor\frac{R g}{Nu}\right\rfloor,\qquad
 M=U_R(C)\oplus\bigoplus_{i=1}^B V_i^{\oplus a},\qquad
 m=(1+2aB)d.
```

由于 $`16/25\le g\le1`$，有 $`1\le a\ll D`$。仅改变移位权，$`0\le1-Nau/(Rg)\le5/D`$。设

```math
 L_0=\frac{m+aBdu}{R},\qquad
 W=\frac{2H^2}{ng}\left(e^{P_1(M)}-L_0\right)
 =\frac{2H^2}{n}\left(c-\frac{au}{Rg}r\right).
```

由 [426 式 (2)](426-height-quail.md)，与 $`Z_*=(2H^2/n)(c-k/N)`$ 相比，

```math
 0\le W-Z_*\le\frac{2H^2}{nN}(k-r+5k/D)
 \ll B^{-1/2}+D^{-1}+o(1).
```

先固定足够大的 $`B,D`$，使充分大时右边不超过 $`1/4608`$。再由 [426 第 4 节](426-height-quail.md)，只须逐个充分大偶数证明

```math
 \boxed{e^{P_1(M)}\ge L_0+\frac{ng}{2H^2}\left(\frac{\Delta M(n)}n-\frac1{2304}\right).}\qquad (1)
```

左边的矩阵 $`M`$ 与右边的主弧差 $`\Delta M(n)`$ 按照各自定义取值。这里 $`L_0\asymp_{B,D} n/H^2`$。对 $`W`$ 的任意固定增量，所需读数增量相对 $`L_0`$ 已是常数量级。这不表示读数本身始终与 $`L_0`$ 同阶，中心配对较多时还会增长。

## 3. 高度比较还差多少

记 $`s=1,\ldots,m`$ 为 Smith 因子的编号。它们都是 5 的幂，乘积为 $`R^m`$，故用几何平均给出

```math
 e^{P_1(M)}\ge m/R.
```

这个界已经利用了全部行列式。按 [353 第 5 节](353-height-circuit.md)，单用 Frobenius 范数给总局部损失作上界不会更强。对充分大的 6 的倍数，[001 第 5 节](001-multiples-of-six.md) 给 $`\Delta M(n)/n\ge1/3-o(1)`$。因而 (1) 的右边比上述界至少多出

```math
 \frac{aBdu}{R}+\frac{ng}{2H^2}(1/3-1/2304-o(1)).
```

第二项本身就与 $`n/H^2`$ 同阶。甚至把移位的实际 Smith 贡献全给出，只在中心块用行列式，也仍不够，因为这至多给 $`L_0`$。这一限制具体针对用行列式或该总高度上界替代局部计算的方案。

下一步检验能否保留同一门槛，同时使全部实奇异值恰为 $`R`$，再确定哪些局部不变量仍能区分方向。Lean 核验权重、取整、常数、合并等式及严格缺口的有限运算。整分块、局部值及解析归约仍是纸面证明。
