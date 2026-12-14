# 106 · 真实素数权的带符号贡献落在哪些特征值上

2026-12-14 · [题面](../README.md) · [主弧与移位](104-pair-cost.md) · [矩阵](105-power-sieve.md) · [Lean](../lean/CriticalBand.lean)

第 105 篇给出了所有向量上的算子范数估计。现在只沿真实素数权及其中心反射计算，可以把中心表示数以外的贡献限制到很小的特征值上。这个定位用不到第 105 篇的外部子群定理，也不需要项目 Main 的零点结论。

## 1. 两个谱区间

沿用 105 的 $`P,H,h,L,w,C,A,F`$，置 $`B=C-A`$。用通常的欧氏内积，$`T=B`$ 或 $`F`$ 时令

```math
 \mu_T=\frac1n\sum_i |\langle w,e_i\rangle|^2\delta_{\lambda_i},
 \qquad T e_i=\lambda_i e_i .
```

取任意实正交归一特征基。这里 $`F`$ 对应题面，$`B`$ 对应全圆上未截平的 $`1-K_n`$。记 $`R=R_w(n)`$，对 $`2\le b\le\sqrt H`$ 令

```math
 I_T(b)=\left\{\lambda:\frac1{bH}\le|\lambda|\le\frac{b d_T^2}H\right\},
 \qquad d_B=1,\quad d_F=h .
```

对每个充分大偶数一致有以下纸面估计

```math
 \begin{aligned}
 \frac{J_w}n
 &=\frac Rn+\int_{I_F(b)}\lambda\,d\mu_F
   +O(1/b+b h^3/H),\\[3pt]
 -\frac1{2Ln}\sum_{j=1}^L(R_w(n+2^j)+R_w(n-2^j))
 &=\int_{I_B(b)}\lambda\,d\mu_B
   +O(1/b+b h/H).
 \end{aligned}\qquad (1)
```

取 $`b=h`$，误差均为 $`O(1/h)`$。第一式中，要违反原题，负特征值一侧的绝对一阶矩必须超过正侧至少 $`R/n+1/1152-O(1/h)`$。第二式中，即使先固定 $`b`$ 再让 $`n`$ 趋于无穷，丢掉的误差也只有 $`O(1/b)`$。

## 2. 主弧只损失一个二重对数

[104 第 2 节](104-pair-cost.md) 的格点证明中，对每个固定格号 $`j`$，令 $`W`$ 为 $`1,\ldots,Q_n`$ 的最小公倍数。记 $`\alpha,\beta`$ 为相应的既约圆周频率，$`d`$ 为差的既约分母。Gram 主矩阵可写成

```math
 \frac{\mu(d)}{\varphi(d)}=\frac1{\varphi(W)}
 \sum_{x\bmod W}^{*}e((\alpha-\beta)x).
```

确实，单位群投影到模 $`d`$ 的单位群上，各纤维等大。任取系数后，右侧二次型是单位类上的平方和。将求和扩大到全部类，正交性给出范数上界 $`W/\varphi(W)\ll\log Q_n\ll h`$。小模数素数分布只在 104 的逐对近似中使用，所需模数至多 $`Q_n^2`$，没有对模 $`W`$ 作素数分布假设。

所以 [104 式 (2)](104-pair-cost.md) 的主弧界可改成 $`O(h/H)`$ 乘权的平方和。再计入截平，得到

```math
 \|F-B\|_{2\to2}\ll h/H.\qquad (2)
```

## 3. 三素数筛的局部损失可以平均

下面把 104 式 (4) 改进到

```math
 \|Aw\|_2^2/n\ll 1/H.\qquad (3)
```

置 $`f(m)=\prod_{p\mid m}(1-1/p)^{-3}`$，只取非零整数。记 $`U=\{n\pm2^j:1\le j\le L\}`$，$`N=2L`$。先证对每个固定正整数 $`r`$，

```math
 \frac1N\sum_{u\in U}f(u)^r+
 \frac1{N^2}\sum_{\substack{u,v\in U\\u\ne v}} f(u-v)^r\ll_r1 .\qquad (4)
```

因子 2 只花固定常数。把奇素部分展开成 $`\sum_{d\mid m}g(d)`$，其中 $`g`$ 支撑在奇平方自由数，$`g(p)=(1-1/p)^{-3r}-1\le C_r/p`$，且对互素数乘法。对 $`0<|m|\le3n`$，截在 $`Z=\exp(\sqrt H)`$ 只花 $`o(1)`$。事实上由 Euler 乘积

```math
 \sum_{d\mid m}g(d)\log d
 \le\prod_{p\mid m,\ p>2}(1+C_r/p)
 \sum_{p\mid m} C_r(\log p)/p\ll_r h^{O_r(1)} .
```

按 $`p\le H`$ 与其余素因子分开即可，参见 [004 第 1 节](004-truncation.md)。固定符号后，$`d\mid n\pm2^j`$ 的频率至多 $`1/r_d+1/L`$，$`r_d`$ 为 2 的阶，$`r_1=1`$。对差先固定一个端点，再对另一端的指数作同一估计，排除相等只会减少计数。

有 $`\sum_{d\le Z}g(d)\ll_r(1+\log Z)^{C'_r}`$，直接除以 $`L`$ 未必够。因此把截点重新取成 $`Z=\exp(H^\rho)`$，其中 $`0<\rho<1/(1+C'_r)`$。上面的对数矩估计仍使尾部趋零。又 $`\sum_d g(d)/r_d<\infty`$，因为 $`r_d\le j`$ 时素因子都整除 $`\prod_{i\le j}(2^i-1)`$。该乘积的对数是 $`O(j^2)`$，这些素因子上的 $`\prod(1+C_r/p)\ll_r(1+\log(2j))^{O_r(1)}`$，再对阶作二进分段即可。这证明了 (4)。

沿用 104 的两素数和三素数大筛。只在局部禁止类重合处损失因子，分别给出

```math
 \begin{aligned}
 \#\{p\in P:u-p\in P\}&\ll nf(u)/H^2,\\[3pt]
 \#\{p\in P:u-p,v-p\in P\}
 &\ll n f(u) f(v) f(u-v)/H^3\qquad(u\ne v).
 \end{aligned}
```

在 $`\|Aw\|^2`$ 中每项权至多 $`H^2`$。相等项用 (4) 的一次矩，贡献 $`O(n/N)`$。其余项用 Hölder 和三次矩，贡献 $`O(n/H)`$。得到 (3)。

## 4. 作用两次的误差

用 $`\|x\|_*=\|x\|_2/\sqrt n`$。因 $`0\le Cw\le3w`$ 逐坐标成立，$`A`$ 的矩阵元非负，(3) 对 $`Cw`$ 也成立。又 $`C`$ 是互补配对位置上的置换，在其余位置为零，$`\|w\|_*^2=H-1+o(1)`$。令 $`E=T-C`$，由 (2)、(3) 得

```math
 \|Ew\|_*+\|ECw\|_*\ll d_T/\sqrt H .
```

由 [003](003-energy.md) 的平方偏差和 [104 式 (5) 的证明](104-pair-cost.md)，有

```math
 \|(C^2-C)w\|_*^2\ll1/H,\qquad
 \|Cw\|_*^2=R/n+O(1/H)\ll h .
```

因为 $`\|T\|\le 3`$，展开 $`(T^2-T)w=(C^2-C)w+ECw+(T-I)Ew`$ 得到

```math
 \begin{aligned}
 \int \lambda^2(1-\lambda)^2\,d\mu_T
 &\ll d_T^2/H,\\[3pt]
 \int\lambda^2\,d\mu_T
 &=R/n+O\left(d_T\sqrt{h/H}+d_T^2/H\right).
 \end{aligned}\qquad (5)
```

第二行只用 $`Tw=Cw+Ew`$。特别地，特征值接近 1 的质量不能直接删除，它提供了中心的正项。

## 5. 切出一阶矩

对 $`0\le l\le u\le1/2`$ 且 $`u>0`$，令 $`P(x)=x\mathbf1_{l\le|x|\le u}`$。对每个实数 $`x`$，

```math
 |x-x^2-P(x)|\le 2l+ux^2+\frac4u x^2(1-x)^2 .
```

在带内用 $`|1-x|\ge1/2`$，低于下端时用 $`|x|< l`$。高于上端而 $`|x|<1/2`$ 时，$`|x(1-x)|\ge u/2`$。其余位置用 $`|x|\le2x^2`$ 和 $`2|1-x|\le u+(1-x)^2/u`$。

在 $`\mu_T`$ 上积分，取 $`l=1/(bH)`$、$`u=bd_T^2/H`$。由 (5) 和总质量 $`O(H)`$，得

```math
 \frac{w^{\mathsf T}Tw}n-\frac Rn
 =\int_{I_T(b)}\lambda\,d\mu_T+
 O\left(\frac1b+\frac{bd_T^2h}H\right).
```

这里 $`d_T\sqrt{h/H}`$ 由括号内两项的几何平均控制。分别代入两个矩阵即得 (1)。

## 6. 核验范围

[CriticalBand.lean](../lean/CriticalBand.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.CriticalBand.scalar 给出第 5 节的逐点界，BOC.CriticalBand.weighted 给出任意有限非负加权和的版本。主弧、筛法、矩阵分解及渐近应用仍是纸面推导。

下一步要控制带内的负一阶矩。对于全圆矩阵，可以先考察删去中心配对位置后剩余的移位图，检验它在 $`1/H`$ 尺度保留哪些谱信息。尚未得到题面下界。
