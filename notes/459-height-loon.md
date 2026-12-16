# 459 · 固定列的共轭平均与圆分单位加权

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightLoon.lean)

[457](457-height-skylark.md) 的前一列在指定嵌入占了几乎整行的质量。若按 [同时比较定理的高度定义](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L191-L239) 遍历全部复嵌入，须区分范数平方的平均与对数的平均。这里先只看核，$`\mathbb E`$ 表示嵌入的均匀平均。

## 1. 合数阶的精确分层

令 $`t=Q/\gcd(Q,j-i)`$。对每个 $`k\mid t`$，以 $`b_k\in[1,M-1]`$ 表示 $`k`$ 模 $`M`$ 的逆，$`h(k)=\min(b_k,M-b_k)`$。有

```math
 \boxed{\mathbb E|\sigma B_{ij}|^2=
 \frac1{\varphi(t)}\sum_{k\mid t}\mu(t/k)\, k^2 h(k).} \qquad (1)
```

确实，$`\gamma\xi^{j-i}`$ 的阶为 $`Mt`$。每个本原根在全部嵌入中出现次数相同。先算全部 $`e`$ 次根的和，写 $`Q=ue+r`$, $`0\le r< e`$。由正交性，

```math
 \sum_{y^e=1}\left|\sum_{l=0}^{Q-1}y^l\right|^2
 = e\{r(u+1)^2+(e-r)u^2\}=Q^2+r(e-r).
```

对 $`Mt`$ 作 Möbius 反演，只需对每个 $`k\mid t`$ 取 $`e=Mk`$ 与 $`e=Mk/2`$ 两层之差。前一余数为 $`kb_k`$，后一余数再模 $`Mk/2`$。两层之差正是 $`k^2(M/2)h(k)`$。除以 $`\varphi(Mt)=(M/2)\varphi(t)`$ 即得 (1)。

本列给一。若 $`Q`$ 为素数，异列都给 $`Q+1`$。一般地，$`\sum_{k\mid t}k^2\le 2t^2`$，因为倒数平方和从第二项起可用相邻倒数之差控制。又 $`t^2/\varphi(t)`$ 随整除递增，奇数 $`Q`$ 满足 $`\varphi(Q)\ge\sqrt Q`$，逐素数幂即知。故

```math
 \max_{i,j}\frac{\mathbb E|\sigma B_{ij}|^2}{Q^2}
 \le\frac{M}{\varphi(Q)}\le\frac M{\sqrt Q}=o(1).
```

于是任何固定重排中，每行有界多个正确位置的平均质量都趋零。这里没有假定 $`r=\alpha/\beta`$ 或列系数与核独立。

## 2. 换成加权平方平均

令 $`L=MQ,\ \eta=\gamma/\xi=e(1/L),\ U=(1-\eta)^{-2}`$。$`1-\eta`$ 是全局单位，因为模此因子后，$`\eta^M,\eta^Q`$ 的几何和分别给 $`Q,M`$，二者互素。对 $`\sigma\eta=\eta^a`$，取 $`0< |a|\le L/2`$。记

```math
 p_a=\frac{|\sigma B_{i,i-1}|}{Q}
   =\left|\frac1Q\sum_{l=0}^{Q-1}\eta^{al}\right| .
```

先用 457 的余弦估计，再用正弦的弦线界，

```math
 1-p_a^2\le4\pi^2 a^2/M^2,\qquad
 (L/(2\pi |a|))^4\le|\sigma U|^2\le (L/(4|a|))^4 .
```

按 $`a`$ 求和，分子可用收敛的倒数平方和，分母仅取 $`a=1`$，得

```math
 \boxed{\frac{\mathbb E\big[|\sigma U|^2(1-p_a^2)\big]}{\mathbb E|\sigma U|^2}
        \ll M^{-2}.} \qquad (2)
```

这对任意一致有界的列测试都有效，保留的仍是各嵌入自己的前一列读数。把每张矩阵乘 $`U`$ 保留所有有限处指数，由乘积公式也保持 $`h_\infty`$ 不变。因此单独乘一个单位无法把 (2) 变成对数高度的集中。下一步把 [455](455-height-kinglet.md) 的相位正权和 (2) 结合，检查如何在一张较大的整张量中先求平方和再取对数。

Lean 核验余数计数的代数式、两层差、素数阶简化、尾界和加权不等式。单位、正交性、反演及渐近结论为纸面结果。
