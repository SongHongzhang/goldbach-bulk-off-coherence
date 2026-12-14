# 123 · 在命中类上消去平滑截断的交叉误差

2026-12-14 · [题面](../README.md) · [离散中心](119-uniform-shift.md) · [配对核](122-compact-shift.md) · [Lean](../lean/SharpShift.lean)

沿用 119 的 $`H=\log n,\ h=\log H,\ Y=\log Q,\ S=\mathfrak S(n)`$ 和 $`[X]=\langle u,Xu\rangle`$。令 $`w_t(x)=t^2x/(x^2+t^2)`$。对所有充分大的偶数和 $`1\le t\le Y`$，有纸面估计

```math
 [w_t(HF)]+[w_t(K_c)]=[G_s]+O(\min(1,S/t)) .\qquad (1)
```

可将 $`HF`$ 换为 $`G=G_s-K_c`$，也可独立地把 $`[w_t(K_c)]`$ 换为 $`\langle v,w_t(B)v\rangle`$。这里 $`v`$ 是分母 1 的标准坐标向量，$`B`$ 如 119。与该篇的平方根误差相比，改进来自一个带符号的交叉项。以下先处理 $`S\le t`$，其余情形沿用 119。

## 1. 实部在命中类上的抵消

设 $`y=(B+it)^{-1}v,\ f=By,\ r=\Re f`$，取 $`\mu`$ 为 122 的命中位乘积测度。把系数向量 $`r`$ 对应的函数记为 $`R=\sum_d r_d e_d`$。由 119 式 (5) 和 $`it y=v-f`$，

```math
 \|f\|\ll\sqrt{S/t},\qquad
 r=B\Re y,\qquad \|\Re y\|\ll t^{-1}\sqrt{S/t} .
```

令 $`B_p`$ 表示将截点 $`Q`$ 换为 $`Q/p`$ 的矩阵，维数不变。按 119 第 3 节，$`\|B-B_p\|\ll1+\log p`$。若 $`p\nmid n,\ p\le Q`$ 且 $`p\nmid d`$，则

```math
 r_{pd}=(B_p\Re y)_d/\sqrt{p-2}
```

其中越界系数视为零。在 $`I_p=1`$ 上，$`e_p=-\sqrt{p-2}`$，配对 $`d,pd`$ 后只剩 $`((B-B_p)\Re y)_d`$。其余坐标上的正交性给出

```math
 \|\mathbf1_{I_p=1} R\|_{L^2(\mu)}^2
 \le \frac{C(1+\log p)^2}{p-1}\frac S{t^3} .
```

记 $`E_z`$ 为 $`\log p\le z`$ 的所有所用坐标都未命中。用并集界和 $`\sum_{p\le x}(\log p)/p\ll\log(2x)`$，对 $`1\le z\le t`$ 有

```math
 \|\mathbf1_{E_z^c}R\|_2\ll(z/t)\sqrt{S/t} .\qquad (2)
```

## 2. 在还没有命中的地方估计配对边缘分布

设 $`g`$ 为 121 的 $`T`$ 或 122 的 $`N`$ 的单端边缘密度，相对于 $`\mu`$。证明

```math
 \|\mathbf1_{E_z}g\|_2\ll\sqrt{S/z},\qquad \|g\|_2\ll1 .\qquad (3)
```

由正支配只要处理 $`T`$。固定移位，除去质量 $`\prod a_p\le V(s)`$ 后各位仍独立。在 $`p\nmid n`$ 时，若 $`p\mid n+s`$ 则边缘不变，否则命中概率从 $`1/(m+1)`$ 变为 $`1/m`$，其中 $`m=p-2`$。因为 $`s`$ 不被奇素数整除，命中类从未被删。密度的平方均值为

```math
 \frac1{m+1}\left(\frac{m+1}m\right)^2
 +\frac m{m+1}\left(\frac{(m-1)(m+1)}{m^2}\right)^2
 =1+m^{-3}.
```

若限制未命中，密度至多 1。由 Mertens 乘积，$`\mu(E_z)\ll S/z`$，因为省去的 $`p\mid n`$ 至多付出 $`\prod_{p\mid n}(1-1/p)^{-1}\asymp S`$。用 $`\mathbb E_s V(s)\ll1`$ 即得 (3)。

从 $`z=1`$ 起逐次加倍，最后一步截到 $`t`$。在 $`E_z\setminus E_{\min(2z,t)}`$ 上，用 (2) 估计 $`R`$，用 (3) 估计 $`g`$，积分代价为

```math
 C(z/t)\sqrt{S/t}\sqrt{S/z}= C(S/t)\sqrt{z/t}.
```

求和得 $`O(S/t)`$。首段 $`E_1^c`$ 为空，末段 $`E_t`$ 用 $`\|R\|_2\ll\sqrt{S/t}`$。于是 $`\int |R|g\,d\mu\ll S/t`$。122 的极小误差可忽略，121 式 (1) 取 $`\epsilon=1/2`$，产生的误差为 $`O(Y^{-1/2}\sqrt{S/t})=O(S/t)`$。这就得到

```math
 |\langle u,DJr\rangle|+|\langle u,K_s Jr\rangle|\ll S/t .\qquad (4)
```

到这里无需子群指数和定理。

## 3. 两个预解式相加

取 $`(X,A)=(K_c,B)`$ 或 $`(G,-B)`$，写 $`E=XJ-JA`$，$`f_A=A(A+it)^{-1}v`$。如 119 第 4 节，$`\|E(v-f_A)\|\ll1`$，$`X(X+it)^{-1}u=Jf_A+O(1/t)`$。在该节实部公式中代入，注意复向量用普通转置，

```math
 [w_t(X)]-\langle v,w_t(A)v\rangle
 =\Re\big((v-f_A)^{\mathsf T}J^*E(v-f_A)\big)+O(1/t+t/H).
 \qquad (5)
```

两次的 $`f_A`$ 互为共轭，$`E`$ 之和是 $`G_sJ`$，所有矩阵为实矩阵。两式相加，右端主项精确为

```math
 [G_s]-2\langle u,G_s Jr\rangle+
 \Re(f^{\mathsf T} J^*G_sJ f).
```

线性项用 (4)，二次项用 120、121 和 $`\|f\|^2\ll S/t`$。这证明了 (1) 的 $`G`$ 版本。按 [118 第 4 节](118-center-sign.md) 换成题面 $`HF`$，误差 $`O(th^{-10}+t e^{-tT_0})\ll1/t`$，因为 $`T_0\to\infty`$ 且 $`t\le Y`$。

## 4. 将中心主弧换成离散矩阵

还要单独估计 (5) 中 $`X=K_c`$ 的右端。由 119 式 (3)，二次项为 $`O(S/t)`$。由 $`J^*J=1+O(1/H)`$ 和 $`\|B\|\ll Y`$，可把 $`J^*E`$ 换为实对称矩阵 $`J^*K_cJ-B`$。只需估计它的首列 $`q`$。

用 117 第 2 节的系数公式，对输出再用带对数权的素数均值和正交性。首列对应的最小公倍数就是行指标 $`d`$。因此对任意固定 $`A_1`$，

```math
 |q_d|\ll\sqrt{S m_d}\,\psi(Y-\log d)+O_{A_1}(H^{-A_1}),
 \qquad \psi(l)=\mathbb E_a\mathbf1_{\log a\le l}\exp((\log a-l)/2).
```

这里 $`a\mid n`$ 按 119 的概率抽取。由 119 式 (4) 从端点按长度 1 分组，得 $`\sum_{d\le Q}m_d\psi(Y-\log d)\ll1`$。又 $`\psi(l)\ll1/(1+l)`$。确实，$`\Pr(x\le\log a\le x+1)\ll1/x`$ 对 $`x\ge1`$ 成立。乘以 $`x`$ 后用 $`\log a=\sum_{p\mid a}\log p`$，先固定 $`a/p`$，去掉互素限制，再用任意对数长度 1 内 $`\sum_p(\log p)/(p-1)\ll1`$。分段求几何和即得。

这给出 $`q_1\ll S/Y`$ 的绝对值界。在 $`\log d\le7Y/8`$ 上，$`q`$ 的二范数至多 $`C\sqrt{S/Y}`$，配以 $`\|r\|\ll\sqrt{S/t}`$ 即够。其余 $`d`$ 使用

```math
 |r_d|/\sqrt{m_d}\ll\sqrt S/t\quad(7Y/8\le\log d\le Y).
```

为证此式，取 $`l=\max(1,t/16)`$，区间 $`[\log d-l,\log d]`$ 内的 $`m_e`$ 总质量至少为 $`c l`$。只计 $`e=p b`$，其中 $`\log b\le Y/8`$，$`b`$ 是允许的基指标。此时 $`p\ge\exp(11Y/16)`$，表示唯一。固定 $`b`$，素数定理在每段长度 1 上给出的倒数和至少为 $`c/Y`$，删去 $`p\mid n`$ 的损失至多 $`O(H e^{-11Y/16})`$。再用 117 式 (2) 得 $`\sum_{\log b\le Y/8}m_b\gg Y`$，即得质量下界。

故区间里有 $`e`$ 使 $`|r_e|/\sqrt{m_e}\ll\sqrt S/t`$。比较 $`B`$ 的两行除去各自的 $`\sqrt{m_d},\sqrt{m_e}`$ 后的差，每个概率差的平方不超过其绝对值，119 式 (4) 给出行差二范数 $`O(\sqrt{1+l})`$。乘 $`\|\Re y\|`$ 即得所需的逐点界。配以 $`\sum m_d\psi(Y-\log d)\ll1`$，得到 $`|\langle q,r\rangle|\ll S/t`$，完成离散替换。

## 5. 核验范围

[SharpShift.lean](../lean/SharpShift.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.SharpShift.hit、marginal、realPart 核验命中抵消、边缘二次矩和复数实部，scale、signedSum 核验分段尺度和标量二次展开。其余为纸面推导。第 3 节沿用 113、110 的 [Bourgain 子群估计](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3)，纯中心比较无需这一输入。

下一步检验能否直接从稀疏的中心配对端点入手，把平滑截断换回题面，减少所需的外部输入。即便消去这些误差，常数方向 $`R_w(n)/n-[K_c]+[G_s]`$ 仍缺题面规定的单侧界。
