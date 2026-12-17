# 686 · 整数基线可调，最后一项的对数几乎全在大素数处

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightAkohekohe.lean)

对每个中心固定 [685](685-height-akiapolaau.md) 的两个有理数 $`a_0/D,a_{k-2}/D`$。用**最小**公分母 $`N`$，写成 $`c/N,B/N`$，故 $`\gcd(N,c,B)=1`$。取 $`U=m^2`$，任意整数 $`U\le M< 2U`$，置

```math
 A=NM-c,\quad \alpha=DM,\quad W=\log(NU),\quad
 g_M=\gcd(A,B),\quad R_M=(A^k-B^k)/g_M^k.
```

这里 $`W\ge2H+o(H)`$ 且至多是 $`H`$ 的固定次幂。[684 式 (1)](684-height-nukupuu.md) 对这些基线一致成立，用各自的 $`\alpha`$。特别地 $`\log A=W+O(1)`$ 且 $`0< |B|=o(NU)`$。

**纸面定理。** 对每个中心，除去比例趋零的基线后，

```math
 \boxed{\sum_{\substack{p\mid R_M\\ p>U/H^4}}\nu_p(R_M)\log p
 =(1+o(1))kW .} \qquad (1)
```

这里只平均辅助整数，不平均原题的偶数。相对误差还不足以在减去基线后判断方向。

## 1. 共同部分

相邻两个 $`g_M,g_{M+1}`$ 的公因子整除 $`N,c,B`$，故两数互素。乘积整除 $`|B|`$，至少一个满足 $`\log g\le W/2`$。这一处 $`\log R\ge k(W/2-O(1))`$。

在整段上，$`p\mid N`$ 时 $`p\nmid g_M`$。其余素数逐幂计一个余类，得到

```math
 \mathbb E_M\log g_M
 \le\sum_{p\mid B}\frac{\log p}{p-1}+\frac{\log|B|}U
 \ll \log W .
```

在 $`W^2`$ 处分段，小素数用 Mertens，大素数用 $`\log|B|\le W`$。由此几乎所有基线都满足 $`\log R_M=(1+o(1))kW`$。

## 2. 小素数计数，含奇异根

置 $`Z=U/H^4`$，$`d_p=\gcd(k,p-1)`$，$`e=\nu_p(k)`$。估计 $`p^l\mid R_M`$ 的概率。其必要条件是 $`\nu_p(A)=\nu_p(B)=b`$。此时等价于

```math
 (A/p^b)^k\equiv (B/p^b)^k\bmod p^l .
```

模 $`p`$ 至多有 $`d_p`$ 个单位根选择。同一选择下，两基线的单位部分 $`x,x'`$ 满足 $`\nu_p(x^k-x'^k)=e+\nu_p(x-x')`$。这是二项展开的提升公式，对二也成立，因为 $`k`$ 奇。具体地，与 $`p`$ 互素的幂不改变同余单位之差的赋值，奇素数的 $`p`$ 次幂增加一。

若 $`p\nmid N`$，同一选择要求基线同余到模 $`p^{b+\max(1,l-e)}`$。故对 $`l`$ 求和，

```math
 \mathbb E_M\nu_p(R_M)\le d_p\left(\frac1{p-1}+\frac e p+
 O\left(\frac{kW}{U\log p}\right)\right).
```

取整只计 $`l\ll kW/\log p`$。若 $`p\mid N`$，必要条件强迫 $`b=0`$，且模 $`p`$ 的选择已定。先按全体基线付 $`\nu_p(N)+e`$ 层，其后每层对应的模数再乘一个 $`p`$，于是上界为

```math
 \nu_p(N)+e+\frac1{p-1}+O\left(\frac{kW}{U\log p}\right).
```

所有取整误差乘 $`\log p`$ 再求和，至多 $`O(k^2W Z/U)=o(kW)`$。整除 $`N`$ 或 $`k`$ 引入的额外项至多 $`O(W+k\log k)`$。

## 3. 平均根数

由 $`d_p=\sum_{d\mid k,\ d\mid p-1}\varphi(d)`$，

```math
 \sum_{p\le Z}\frac{d_p\log p}{p-1}\ll k^2+\tau(k)\log Z=o(kW).
```

对 $`p\le e^k`$ 直接用 $`d_p\le k`$。更大处按 [481](481-height-wigeon.md) 所用的 Siegel–Walfisz 界，对 $`d\mid k`$ 有 $`d\le\log x`$，在 $`1\bmod d`$ 上素数对数权和为 $`x/\varphi(d)+O(x/\log^5 x)`$。分部求和，乘回 $`\varphi(d)`$，每个除数代价 $`O(\log Z)`$。最后只需 $`\tau(k)\le2\sqrt k`$。于是小素处的期望对数为 $`o(kW)`$，用 Markov 不等式得 (1)。

**影响。** 对 (1) 中这些基线，685 式 (2) 中的平方和至少为 $`(2-o(1))H kW`$。所需尺度比只用最小素数时还小。下一步检验这种集中是否由保留方向本身强制。允许对普通矩阵作归一算子范数为小量的扰动，仍使前 $`k-1`$ 个 Smith 因子为一，尝试用互素的小素数乘积降低平方和。此检验会改变有限处，不预设其可用于估计原矩阵。

Lean 核相邻公因子、乘积、差分、互素性和平均计数代数。素数分布与提升计数为纸面。
