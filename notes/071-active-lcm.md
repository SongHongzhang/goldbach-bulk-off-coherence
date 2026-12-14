# 071 · 一个中心的低值能在多少个偶数上重现

2026-12-14 · [题面](../README.md) · [前一篇](070-enlarge-step.md) · [Lean](../lean/ActiveLcm.lean)

沿用 [068](068-conductor-blocks.md) 的记号，写

```math
 R(m)=J(m)/m-E_n^{(Q)}(m),\qquad
 H=\log n,\quad h=\log H,\quad k=\log h,\quad G=H\exp(-\sqrt h).
```

取下文选定的辅助弧上限 $`Q`$。对充分大的 $`n`$，在 $`[n,2n]`$ 内至多排除 $`n\exp(-3G)/Q`$ 个偶数后，每个剩余偶数 $`m`$ 都有如下性质。若

```math
 R(m)<-1/1152-Ck/h
```

且常数 $`C`$ 足够大，则以 $`m`$ 为端点、长度为 $`n\exp(-G)`$ 的某个区间内，至少有 $`n\exp(G)/Q`$ 个偶数 $`v\in[n,2n]`$ 满足 **实际的** $`J(v)/v<-1/1152`$。这是纸面结论。前提中扣除了弧外项，因此单靠弧外项造成的低值不在推论之内。

## 1. 先避开所有可能的公倍数

按 [066](066-conductor-gap.md) 取 $`\epsilon=1/4`$ 和相应的固定 $`\delta`$。在选择 $`Q`$ **之前**，对该文式 (1) 中导子不超过 $`Y^2`$ 的整张表连同极点，取不同导子的集合，大小 $`r=O(h^{1/4})`$。将每个子集的最小公倍数取对数，空集取 0。从 $`\log Y`$ 起排 $`2^r+1`$ 个左开右闭、长度 $`8G`$ 的相邻区间，总长为 $`o(\delta H)`$。取一个空区间的中点为 $`\log Q`$。每个这样的最小公倍数 $`e`$ 均满足

```math
 e\le Q\exp(-4G)\quad\text{或}\quad e>Q\exp(4G).
```

单元素子集也在其中，且 $`4G>2h^2`$，故 066 的尾估计仍适用。以下只用按 066、067 筛选后的表 $`\mathcal I_0`$。

令 $`B=\lfloor h^{24}\rfloor`$。对每个中心 $`m`$，取表内所有满足 $`d/(d,m)\le B`$ 的不同导子组成集合 $`A`$，包括符合条件的小导子。令 $`e=\mathrm{lcm}(A)`$。则

```math
 e\mid m u,\qquad u=\prod_{d\in A}\frac d{(d,m)}\le B^r=:b.
```

固定 $`A,u`$，由正倍数计数至多有 $`2nb/e`$ 个中心。故第二种情形的总数至多为

```math
 2^r b^2(2n/Q)\exp(-4G)=o(n\exp(-3G)/Q).
```

## 2. 同时计入导子和外部素因子

现在固定第一种情形的 $`A`$。设

```math
 s=\log(Q/e)\ge4G,\qquad z=s/4,\qquad M=\lfloor\exp(s/h)\rfloor.
```

从 $`e\prod_{p\le z}p`$ 出发按 070 扩大步长，固定处理顺序。由素数定理，所得偶数 $`D`$ 满足

```math
 e\mid D,\qquad \log(D/e)\le (1+o(1))z+rs/h< s/3,
 \qquad d\nmid D\Longrightarrow d/(d,D)>M
```

（最后一式限于表内导子）。令 $`\mathcal P`$ 为 $`z< p\le H^3`$ 中不整除 $`D`$ 的素数。对任意正整数 $`a`$，记 $`g_F=\prod_{p\in F}p`$，则

```math
 \sum_{\substack{F\subseteq\mathcal P\\ |F|=a}}g_F^{-1}
 \le H^{-a/2}\prod_{p\in\mathcal P}(1+\sqrt H/p)
 \le \exp(-ah/2+O(\sqrt H h)).
```

对原中心取 $`a=\lceil64z/h\rceil`$。若 $`g_F\mid m`$，因 $`(e,g_F)=1`$，有 $`eg_F\mid m u`$。故含至少这么多外部素因子的中心数，对固定的 $`A`$ 至多为

```math
 \frac{2nb^2}e\exp(-8s+O(\sqrt H h))
 =\frac{2nb^2}Q\exp(-7s+o(G)).
```

对所有 $`A`$ 求和仍为 $`o(n\exp(-3G)/Q)`$。这一步利用了 $`s`$ 随 $`e`$ 变化。若固定取 $`z=G`$，上式中的节省就未必能抵消 $`Q/e`$。

## 3. 原中心只需单向比较

对余下的中心，外部整除素数的倒数和至多为 $`a/z+O(H^{-2})=O(1/h)`$。令 $`t=m\bmod D`$，用 [069](069-progression-projection.md) 的记号，设

```math
 W=\mathfrak S(m)/\mathfrak S_D(t),\qquad
 V=\prod_{\substack{p\mid m\\p\nmid D}}(1-1/p)^{-1}.
```

有 $`V=1+O(1/h)`$ 和 $`W=V(1+O(1/z))`$。由 [060 第 5 节](060-progression-tail.md)，将外部整除素数的乘积记为 $`P`$，得到

```math
 \frac{M_m(m)}m
 =\sum_{l\mid P}\frac{C_D(q_0/l;t)}{\varphi(l)}
 +O(h/z+h/H+H^{-8})
 \le W C_D(q_0;t)+O(1/h).
```

这里按 069 固定题面截点到 $`q_0`$。由 [041 第 6 节](041-progression-mean.md) 的有界误差比较，只有 $`l>1`$ 时需要付出常数误差，权和为 $`V-1`$。若直接逐项取绝对值，会多损失一个 $`h`$。

原中心所有未整除 $`D`$ 的导子都不在 $`A`$ 中，故 070 式 (4) 在原中心适用。于是

```math
 R(m)\ge W U_D(m;t)-O(k/h).
```

## 4. 余类中的典型项

从 $`m`$ 向较长的一侧取长 $`y=n\exp(-G)`$ 的闭区间，限于 $`v\equiv t\pmod D`$。项数满足

```math
 N\ge y/D\ge(n/Q)\exp(2s/3-G)\ge(n/Q)\exp(5G/3).
```

以下三种例外的比例都趋于零。

- 由 070 的间距界，有未整除步长的导子在 $`v`$ 处商不超过 $`B`$ 的比例至多为 $`r(1/N+B^2/M)`$。
- 对数列项改取 $`a'=\lceil z/h^2\rceil`$。每个相应的 $`g_F\le H^{3a'}=n^{o(1)}`$ 与步长互素，整除比例至多为 $`2/g_F`$。由第 2 节的乘积界，含至少这么多外部素因子的比例为 $`O(\exp(-s/(10h)))`$。余项的外部倒数和为 $`O(h^{-2})`$，故按 070 第 4 节可分别替换奇异级数与题面主弧，误差均为 $`O(1/h)`$。
- 由 068 式 (3)，弧外项模长超过 $`1/H`$ 的比例为 $`O(nH^8/(QN))`$。

其余项按 070 式 (4) 有 $`J(v)/v=U_D(m;t)+O(k/h)`$。即使 $`m`$ 是右端点也可把复幂固定在该处，误差至多为 $`O(h^{25}y/n)`$。因 $`W>0`$ 且 $`W=1+O(1/h)`$，第 3 节的不等式和开头的严格低值条件给出所需结论。

## 5. 核验范围

[ActiveLcm.lean](../lean/ActiveLcm.lean) 依赖 [EnlargeStep.lean](../lean/EnlargeStep.lean)。在 [009](009-marks.md) 的环境下将两文件置于同一目录，先编译后者为 EnlargeStep.olean，并将该目录加入 LEAN_PATH。Lean 4.36.0 严格核验通过，仅使用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.ActiveLcm.lcm_dvd_product | 最小公倍数整除中心与各商之积 |
| BOC.ActiveLcm.count_scale | 固定正乘子的倍数计数 |
| BOC.ActiveLcm.count_scales | 对乘子取并集 |
| BOC.ActiveLcm.count_active | 给定导子集且各商有界时的中心数上界 |

解析估计与重现结论为纸面推导。指定偶数仍可能在被排除的集合内，且弧外项的逐点下界尚缺。冻结命题未证。
