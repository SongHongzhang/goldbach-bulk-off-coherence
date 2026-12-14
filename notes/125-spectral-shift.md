# 125 · 绝对一阶矩的移位差一致有界

2026-12-14 · [题面](../README.md) · [二次式](124-direct-arc.md) · [配对核](122-compact-shift.md) · [Lean](../lean/SpectralShift.lean)

沿用 124 的记号，令 $`r_t(x)=x^2/(x^2+t^2)`$。对所有充分大的偶数有以下纸面估计，常数与 $`n`$ 无关。

```math
 \int_0^\infty
 \left|[r_t(HF)]-[r_t(K_c)]-
 \frac{R_w(n)}{nH}\frac{H^2}{H^2+t^2}\right|\,dt\ll1 .\qquad (1)
```

用 $`\int_0^\infty r_t(x)\,dt=\pi|x|/2`$ 积分，分别保留与去掉中心配对，得到

```math
 [|HF|]=R_w(n)/n+[|K_c|]+O(1),\qquad
 [|G|]=[|K_c|]+O(1).
```

第 119 篇分别与离散模型比较，误差是 $`O(\log(2\mathfrak S(n)))`$。这里直接将两个预解式的虚部相减。

## 1. 端点上的纯虚项

记 $`H=\log n,\ h=\log H,\ Y=\log Q`$。对实对称矩阵 $`X`$ 和复向量 $`b`$ 取

```math
 L_X(b)=b^{\mathsf T}(X+it)b-2it\,u^{\mathsf T}b,\qquad
 e=(X+it)b-it u .
```

由 [124 第 3 节](124-direct-arc.md) 的二次恒等式和逐个特征值的计算，

```math
 [r_t(X)]=\|u\|^2+\frac{\Im L_X(b)}t+O(\|e\|^2/t^2).
```

在 $`1\le t\le H^2`$ 上用该节的 $`A=-B,\ f=A(A+it)^{-1}v,\ q=v-f,\ b=Jq`$。分别给 $`G,HF`$ 使用 $`b,b'=(1-P)b+it(HC+it)^{-1}Pu`$，残差均为 $`O(1)`$。在作差时，$`G`$ 项及截平项共改变 $`O(\sqrt{h/H})`$。旧端点部分是

```math
 it\big((PJf)^{\mathsf T}PJf-\|Pu\|^2\big).
```

新端点部分取虚部除以 $`t`$ 后是 $`[r_t(HC)]-\|Pu\|^2`$。两项相减才消去常数，得到

```math
 [r_t(HF)]-[r_t(G)]-[r_t(HC)]
 =-\Re((PJf)^{\mathsf T}PJf)
 +O(t^{-2}+\sqrt{h/H}/t).
```

平方项的绝对积分至多 $`C(h/H)\int_1^\infty\min(1,Y^2/t^2)\,dt\ll hY/H`$。在 $`t<1`$ 用 $`\|u\|^2\ll1`$，在 $`t>H^2`$ 用 $`[r_t(X)]\le\|Xu\|^2/t^2`$。涉及的矩阵均满足 $`\|X\|\ll H`$，由反射、移位平均和 Parseval 即知。尾积分有界。最后 $`[r_t(HC)]=\|Pu\|^2 H^2/(H^2+t^2)`$，且按 [003](003-energy.md) 对数权的平方误差，

```math
 H\|Pu\|^2-R_w(n)/n
 =\frac1{2n}\sum_{x+y=n,\ x,y\in P_n}(\log x-\log y)^2\ll 1/H.
```

## 2. 留下一个移位二次型

对 $`G,K_c`$ 分别用 $`b,\bar b`$。两个二次式中的 $`it`$ 项取虚部后相同，中心项也相同。因此

```math
 [r_t(G)]-[r_t(K_c)]
 =\Im(q^{\mathsf T}M q)/t+O(t^{-2}),\qquad M=J^*G_sJ .\qquad (2)
```

在 [121](121-shift-tail.md)、[122](122-compact-shift.md) 的命中位空间，把 $`M`$ 换为 $`T-N`$ 在 $`d\le Q`$ 上的压缩，算子误差为 $`O(Y^{-1/2})`$。它是实矩阵，故在 (2) 中的绝对积分代价至多

```math
 C Y^{-1/2}\int_1^\infty \min(1,Y/t)\,\frac{dt}t\ll1,
```

因为 $`\|q\|\le1`$ 且 $`\|\Im q\|\le\|f\|\ll\min(1,Y/t)`$。下面分别处理 $`T,N`$，利用逐点的 $`0\le N\le C T`$。

## 3. 没有双命中的部分

没有一个素数被两端同时命中时，核的 Hilbert–Schmidt 范数由 122 式 (2) 一致控制。固定移位时，双命中坐标组只留下一个对角原子。将此部分压缩，再转到 $`A`$ 的实正交特征基，所得矩阵记为 $`K`$。写 $`v_i`$ 为该基中 $`v`$ 的坐标，$`q_i=v_i Q_i`$，其中

```math
 Q_i=\frac{it}{\lambda_i+it},\qquad
 \int_0^\infty |\Im Q_i|\,\frac{dt}t\le\pi/2 .
```

零特征值时被积函数为零。因 $`|Q_i|\le1`$，积分与有限和的三角不等式给出

```math
 \int_1^\infty |\Im(q^{\mathsf T}K q)|\,\frac{dt}t
 \le\pi\sum_{i,j}|K_{ij}v_iv_j|\le\pi\|K\|_{\rm HS}\ll1 .
```

## 4. 同时命中时，虚部有额外衰减

记 $`\mathcal Q=\sum q_d e_d`$，取 122 的乘积测度 $`\mu`$。固定移位 $`s`$，双命中只能发生在 $`B_s=\{p\le Q:p\nmid n,\ p\mid n-s\}`$ 上。令 $`U_s`$ 为一端至少命中 $`B_s`$ 中一位的事件。对 $`p\in B_s`$，如 [123 第 1 节](123-sharp-shift.md) 配对 $`d,pd`$。常数向量 $`v`$ 无虚部，而 $`f`$ 在命中类上只剩中心矩阵与其截点平移之差。由 [119 第 3 节](119-uniform-shift.md) 得

```math
 \|\mathbf1_{I_p=1}\Im\mathcal Q\|_2
 \le\frac{\|B-B_p\|}{\sqrt{p-1}}\|(A+it)^{-1}v\|
 \ll \frac{1+\log p}{t\sqrt{p-1}} .
```

用并集界，再记 $`r_p`$ 为 2 模 $`p`$ 的阶。由 [108 第 1 节](108-split-spectrum.md) 的阶尾界，

```math
 \mathbb E_s\|\mathbf1_{U_s}\Im\mathcal Q\|_2^2
 \ll t^{-2}\sum_{2< p\le Q}\frac{(1+\log p)^2}{p-1}
 \left(\frac1{r_p}+\frac1L\right)\ll t^{-2}.
```

第一部分按二进区间求和，第二部分至多 $`O((1+Y)^3/L)`$。双命中核逐点受 $`C\mathbb E_s T_s`$ 限于同一事件的部分控制。先取函数绝对值，再用 $`\|T_s\|\ll V(s)`$ 和 $`\mathbb E_s V(s)^2\ll1`$。由于实部范数至多 1，二次型虚部的绝对值至多

```math
 C\mathbb E_s V(s)\|\mathbf1_{U_s}\Im\mathcal Q\|_2\ll1/t.
```

按 $`dt/t`$ 积分即得常数界，与前几节合并证明 (1)。

## 5. 核验范围

[SpectralShift.lean](../lean/SpectralShift.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.SpectralShift.imaginary、endpoint、conjugateDiff 核对虚部与端点，pair、hs、cost 核对乘积、双指标求和与归一化的 Cauchy 不等式。积分、筛法与算子比较为纸面推导，无需子群指数和定理。

即使正负谱的合计误差有界，题面仍要求 $`R_w(n)/n-[K_c]+[G_s]`$ 的有向下界。下一步检查保留符号后，随尺度变化的总变差能否也一致有界。
