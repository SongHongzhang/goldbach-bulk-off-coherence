# 281 · 一个商环乘法矩阵的局部值恢复有向差

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisQuot.lean)

[280](280-axis-frob.md) 的逐对矩阵在三个取值处都有单位最大子式。现在把每行乘积作为商环乘法的一个特征值。取一次比值时分母的中心只放**一份**，所缺的一倍由尺度决定。

## 1. 只用单端多项式构造矩阵

沿用 280 的记号。设 $`H=\log n`$，$`h=\log H`$，$`U_0=Nn/H^2`$，$`m=|P|`$。取 $`K=\mathbb Q(\theta)`$ 及 $`B=K[X]/(f)`$。对 $`z=3,3\theta^{D},3\theta^{-D}`$ 分别构造 $`B`$ 中的元素

```math
 b_z(X)=\prod_{i=0}^{L-1}
 X^{m2^i}(\sigma^i f)(z/X^{2^i}).
```

每个因子都是多项式，可逐步模 $`f`$ 计算。以标准幂基写出乘以

```math
 b_{3\theta^D}\,b_{3\theta^{-D}}/b_3
```

的 $`m`$ 阶矩阵 $`T`$。在 $`p`$ 对应的根 $`\theta^{p-n/2}`$ 上，$`b_z`$ 等于 280 第 2 节 $`K_z`$ 第 $`p`$ 行的各项之积。每项非零，所以除法合法。根的评价矩阵是该处整可逆的 Vandermonde 矩阵，因而可以用评价后的对角矩阵计算局部值。

写 $`c_p=\mathbf1_{n-p\in P}`$，$`k_p`$ 为所有 $`w=n\pm2^j`$ 中满足 $`w-p\in P`$ 的个数，$`1\le j\le L`$。由 280 式 (1) 的逐因子计算，所得对角元赋值为

```math
 k_p-Lc_p.
```

## 2. 一次读数

令 $`a`$ 为 $`e^a=1+2a`$ 的唯一正根。严格凸性、零点处的导数以及无穷远增长给出存在唯一性。取距离 1，二进尺度为 $`a/(L\log 2)`$。写 $`V`$ 为 [14 日稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 的局部矩阵值取指数。允许有负赋值，亦可对整个矩阵乘 $`2^L`$ 再按标量规则换回。则

```math
 \boxed{V(T)=m+\frac aL\left(Nr_n-\sum_{w\ne n}r_w\right)
 +O\left(\frac mL\sqrt{\frac hH}\right).} \qquad (1)
```

求和只遍历题面的移位。这里中心与移位使用不同近似。令 $`x_p=ak_p/L`$，则

```math
 V(T)=\sum_{p\in P}e^{ac_p-x_p},\qquad
 e^{ac_p}=1+2ac_p.
```

对 $`x\ge0`$，由 $`1+x\le e^x`$ 得 $`1-x\le e^{-x}\le1-x+x^2`$。从而

```math
 \left|e^{ac_p-x_p}-(1+2ac_p-x_p)\right|
 \le x_p^2+2ac_px_p.
```

主项求和恰好给出 (1) 中所写的差。中心若也线性化就会少算一半。

## 3. 交叉项的损失

由 [106 第 3 节](106-critical-band.md) 的二、三素数上筛及式 (4)，一致有

```math
 \sum_{p\in P}k_p^2
 \ll \frac{Nn}{H^2}+\frac{N^2n}{H^3}\ll m,\qquad
 \sum_{p\in P}c_p=r_n\ll nh/H^2.
```

具体而言，平方中的相等移位用一次矩，不同移位对三个局部因子分别用三次矩，再用 Hölder。这里取完整 $`P`$，直接用 106 的计数上界，少量小素数也可逐个加回。中心单独用二元上筛及 $`s_n\ll h`$。因此平方项之和为 $`O(m/L^2)`$，交叉项之和由 Cauchy 至多为 $`O((m/L)\sqrt{h/H})`$，证明了 (1)。

## 4. 恢复原题还差的估计

因为 $`U_0\asymp m`$，由 (1)、[275](275-axis-error.md) 和 [233 式 (3)](233-pair-mean.md)，只需证明逐大偶数有

```math
 \boxed{\Delta(n)+\frac{L}{aU_0}(V(T)-m)
 -(s_n-\overline s)\ge -1/1152+\eta,\qquad\eta>0.} \qquad (2)
```

等价精度是 $`V(T)/m`$ 的绝对误差 $`o(1/H)`$ 即够。这个构造没有逐对输入配对表，仍不能由商环维数得到 (2)。下一步调整评价点，使所有非二进有限处都不再贡献额外因子，检验同时比较能否利用这一点。

[AxisQuot.lean](../lean/AxisQuot.lean) 严格核验 8 条声明，限标准三公理子集。包含假定尺度方程后的中心等式、指数上下界、逐行及求和的余项、归一化及交叉项配方。商环与局部值计算、筛估计和整体归约是纸面证明。原题未证。
