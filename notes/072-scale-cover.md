# 072 · 从违反下界的点数反推导子范围

2026-12-14 · [题面](../README.md) · [前一篇](071-active-lcm.md) · [Lean](../lean/ScaleCover.lean)

若低值点对应的导子太小，沿数列重现的点数就会超过全部违反点数。若导子太大，倍数又不够用。

## 1. 结论

按 [066](066-conductor-gap.md) 取 $`\epsilon=1/4`$，记 $`H=\log n,\ h=\log H,\ k=\log h,\ Y=n^\delta`$。固定 $`A\ge4`$，令 $`L=\exp(h/k),\ \alpha=1-Ak/h`$。取充分大的固定常数 $`C`$，允许依赖 $`A`$。在 $`[n,2n]`$ 的偶数中记

```math
 X=\#\{m:J(m)/m<-1/1152-Ck/h\},\qquad
 Z=\#\{m:J(m)/m<-1/1152\}.
```

若 $`n`$ 充分大且 $`(n/Y^2)\exp(h^3)\le X\le n/Y`$，则至多 $`\exp(O(h^{1/4}k))`$ 个正整数 $`q`$ 的倍数覆盖上述 $`X`$ 个点中除 $`o(X)`$ 以外的所有点。写 $`T=\log(Z/X)`$，每个模数都满足

```math
 \frac nZ\exp\big(-O_A(L+T^\alpha)\big)
 \le q\le \frac nX\exp(\sqrt h).
 \qquad (1)
```

每个 $`q`$ 都是同一张零点表内某些导子的最小公倍数除以一个至多 $`\exp(O(h^{1/4}k))`$ 的因子。特别地，若 $`Z/X`$ 有界，模数的对数集中在 $`\log(n/X)+O_A(L)`$ 内。这是纸面必要条件。

## 2. 从点数选择辅助弧

从 $`\log(nH^{12}/X)`$ 起按 066 第 3 节只避开单个导子的对数。所需长度 $`O(h^{9/4})`$，故可选

```math
 nH^{12}/X\le Q\le(n/X)\exp(h^3),\qquad Y\le Q\le Y^2.
```

由 [068 式 (3)](068-conductor-blocks.md)，弧外项模长大于 $`1/H`$ 的偶数只有 $`O(X/H^4)`$ 个。对其余深度违反点，071 的 $`R(m)`$ 仍低于题面下界至少 $`(C-1)k/h`$。

沿用 071 第 1 节的活跃导子集合（此处记为 $`S`$）、最小公倍数 $`e`$ 和乘子 $`u\le b`$，故 $`e\mid mu`$。由该节计数，$`e>(n/X)\exp(\sqrt h)`$ 的点至多有 $`2^{r+1}b^2 X\exp(-\sqrt h)=o(X)`$，其中 $`r=O(h^{1/4})`$。只剩 $`s=\log(Q/e)>0`$ 的情形。若 $`s< L`$，已经有 $`e\ge(n/Z)\exp(-L)`$。以下设 $`s\ge L`$。

## 3. 用不同的截点计数和构造步长

令 $`z=s^\alpha`$。按 [070](070-enlarge-step.md) 从 $`e\prod_{p\le z}p`$ 开始扩模，取 $`M=\lfloor\exp(\sqrt z)\rfloor`$。因 $`z\ge L\exp(-A)`$，素数定理与 $`r\sqrt z=o(z)`$ 给出

```math
 \log(D/e)\le 2z\le 2\exp(-A)s< s/4.
```

在原中心先只关注 $`s< p\le H^3`$ 且 $`p\nmid D`$ 的素数。取 $`a=\lceil16s/\log s\rceil`$，将 071 第 2 节的生成参数换成 $`\sqrt s`$。对固定 $`S`$，被至少 $`a`$ 个这样的素数整除的中心数至多为

```math
 \frac{2nb^2}e\exp(-a\log s/2+O(\sqrt s\,h))
 \le\frac{2nb^2}Q\exp(-6s).
```

这里 $`\sqrt s\,h=o(s)`$，对所有集合求和后为 $`o(X)`$。其余中心大于 $`s`$ 的外部素因子倒数和为 $`O(1/\log s+H^{-2})`$。由 [053](053-window-gap.md) 所用的 Mertens 公式，中间一段即使全取也只有

```math
 \sum_{z< p\le s}\frac1p
 =-\log\alpha+O(1/\log z)=O_A(k/h).
```

故仍可用 071 第 3 节的单向比较，得到 $`R(m)\ge W U_D(m;t)-O_A(k/h)`$，其中 $`W=1+O_A(k/h)>0`$。若直接用 $`z`$ 替代上面计数中的 $`s`$，节省就可能抵不过 $`Q/e`$。

## 4. 用全部违反点数限制步长

从原中心向较长侧取长 $`n/H^2`$ 的区间，考察同一余类。其项数 $`N\ge n/(H^2D)\ge (n/Q)\exp(3s/4)/H^2`$。复幂变化的误差为 $`O(h^{25}/H^2)`$。逐项复核 071 第 4 节的三种例外。

- 商过小的比例至多为 $`r(1/N+B^2/M)=o(1)`$。
- 对 $`z< p\le H^3`$ 中不整除步长的素数，取 $`a'=\lceil z/h^2\rceil`$，生成参数用 $`\sqrt z`$。相应素数乘积至多为 $`H^{3a'}=n^{o(1)}`$。例外比例至多为 $`2\exp(-a'\log z/2+O(\sqrt z\,h))=o(1)`$，其余项的外部倒数和为 $`O(h^{-2})`$。
- 弧外项超限的比例为 $`O(H^{10}\exp(-3s/4))`$。

因此选定足够大的 $`C`$ 后，至少一半的项实际违反下界。于是

```math
 Z\ge\frac{n}{2H^2 e}\exp(-2s^\alpha),\qquad
 s\le T+h^3+\log(2H^2)+2s^\alpha.
```

由 $`2s^\alpha< s/4`$ 得到 $`s=O(T+h^3)`$。代回第一式即得 (1) 对 $`e`$ 的下界。最后取 $`q=e/(e,u)`$，则 $`q\mid m`$。至多有 $`2^r b`$ 种选择，且 $`\log b=o(L)`$，故 (1) 对这些模数也成立。

## 5. 核验范围

[ScaleCover.lean](../lean/ScaleCover.lean) 与 071 使用同一环境，依赖 [EnlargeStep.lean](../lean/EnlargeStep.lean)。Lean 4.36.0 严格核验通过，仅使用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.ScaleCover.size | 约去公因子后不同模数的个数上界 |
| BOC.ScaleCover.lower | 模数为正，且缩小倍数不超过乘子上界 |
| BOC.ScaleCover.covers_iff | 倍数覆盖与存在允许的乘子等价 |
| BOC.ScaleCover.cover | 有限集合的覆盖结论 |

区间选择、解析估计和 (1) 为纸面推导。若深度违反点极少，本结论不能排除它们。冻结命题仍未证。
