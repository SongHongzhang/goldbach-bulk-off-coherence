# 147 · 最优修正必须先填满哪些位置

2026-12-14 · [题面](../README.md) · [Lean](../lean/MirrorQuota.lean) · [反射修正](146-sparse-reflect.md) · [移位权](145-free-color.md)

沿用 146 中的记号，令 $`P=P_n`$，$`S=n-P`$，$`s=\mathbf1_S`$。给定 $`0<M\le H/100`$，在支撑于 $`[1,n]`$ 的所有 $`0\le F\le M`$ 中最大化

```math
 \Phi(F)=2B(a,F)-B(F,F).
```

要求支撑大小至多为整数 $`N`$。对所有充分大的偶数，任何最大值点都满足下述条件。

- $`N\le |P|`$ 时，恰在 $`S`$ 中选 $`N`$ 个位置，每处取 $`M`$，其余位置取零。
- $`N\ge |P|`$ 时，$`S`$ 上每处取 $`M`$。

只允许奇数位置时两条仍成立。特别是 $`N=|P|`$ 时唯一的最大值点为 $`Ms`$，尽管 [146](146-sparse-reflect.md) 的反射列取值随素数变化。

## 1. 逐点的间隔

令 $`\ell=KRa`$，$`R`$ 和 $`K`$ 按 146 在全体整数上作用。对 $`0\le f\le M`$ 写

```math
 G_f=(1-\tau)R(a-f)-KR(a-f).
```

若 $`x\in S`$，令 $`p=n-x`$。对每个 $`j`$，$`p\pm 2^j`$ 中有一个能被 3 整除，该位置的权为零，另一个位置的权至多为

```math
 \log(p+\sqrt n)\le \tfrac32\log p+\log 2 .
```

这里用到 $`p^3>n`$。于是 $`\ell(x)\le (3/4)\log p+1/2`$。对任意允许的 $`f`$ 均有

```math
 G_f(x)\ge (1-\tau)\log p-\ell(x)-M\ge H/16\quad(x\in S),
 \qquad G_f(x)\le M\quad(x\notin S).
```

第二个界用 $`Ra(x)=0`$ 和 $`KRf(x)\le M`$。现在对任意两列有精确恒等式

```math
 \Phi(g)-\Phi(f)=2\langle G_{(f+g)/2},g-f\rangle .
```

可行集为有限个紧盒的并。若有可用位置，在 $`S`$ 中增大任何未满的取值都会严格改善目标。若配额用完却有 $`S`$ 中的空位，将外面某个正值整个移入该空位也会严格改善。这证明两条断言。特别地，当 $`N=|P|`$ 时，外部质量至多等于内部的缺额，故

```math
 \Phi(Ms)-\Phi(F)\ge \frac{H}{10n}\sum_{x\in S}(M-F(x)).
```

## 2. 支撑等于素数个数时的精确高度

令 $`D>0`$，求满足 $`\Phi(F)=D`$ 的最小非负高度 $`m`$，配额为 $`|P|`$。写

```math
 U=B(a,s),\qquad V=B(s,s),\qquad \lambda=\langle \ell,s\rangle .
```

则

```math
 \boxed{\displaystyle
 m=\frac{D}{U+\sqrt{U^2-VD}}
   =\frac D2+\frac{DW}{2H}
       +O\left(\frac{Dh+D^2h}{H^2}\right).}\qquad (1)
```

这里 $`W=\langle Ka,a\rangle`$。由 [003](003-energy.md) 的筛上界及 [146](146-sparse-reflect.md) 的差相关估计，

```math
 |V|\ll h/H^2,\qquad U=1-\lambda+O(H^{-2}),\qquad
 \lambda\le 3W/H\ll 1/H .
```

第一式对中心和移位均按素数和计数，反射两端只交换正负号。最后一式因 $`Ra\ge Hs/3`$ 且 $`\langle\ell,Ra\rangle=W`$。再看 $`H\lambda-W=\langle\ell,Hs-Ra\rangle`$。在 $`p\ge n/H^4`$ 时，每个对数的损失至多 $`4h`$，较小的素数总共至多贡献 $`H^2/H^4`$。故 $`\lambda=W/H+O(h/H^2)`$。

因 $`D\ll h`$，(1) 中的根存在且为 $`O(D)`$。它给出 $`2Um-Vm^2=D`$，第 1 节的严格单调性排除了更小的高度。再由 $`2m=(D+Vm^2)/U`$ 得展开。与 146 的未归一化修正 $`cRa`$ 相比，最小高度低了 $`D/(2H)+o(D/H)`$。两种匹配要求不同，(1) 的精确系数通过 $`V`$ 用到了真实配对，146 的系数只需差相关。

## 3. 更少的位置

若 $`N/|P|=\rho`$ 在 $`[\rho_0,1]`$ 内，固定 $`\rho_0>0`$，则最小高度为 $`D/(2\rho)+O_{\rho_0}(D/H)`$。事实上，对任意 $`N`$ 元子集 $`T\subset S`$，有

```math
 B(a,\mathbf1_T)=\rho+O(1/H),\qquad
 |B(\mathbf1_T,\mathbf1_T)|\ll h/H^2 .
```

中心对数换成 $`H`$ 的总损失除以 $`n`$ 至多为 $`(H|P|-\sum a)/n=O(1/H)`$，移位总损失至多为 $`\lambda`$。二次项逐项用全体 $`S`$ 支配。对每个子集解第 2 节的方程，再用第 1 节即得。下一步计算多给 $`n/H`$ 量级的位置能带来多少收益。

[MirrorQuota.lean](../lean/MirrorQuota.lean) 按 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.MirrorQuota.modThree、saving、exchange、gap 核验余类与数值间隔，change、solve、expansion 核验中点差分和根式代数。极值、筛及渐近式为纸面推导。上述结论没有给出原题所需的逐偶数下界。
