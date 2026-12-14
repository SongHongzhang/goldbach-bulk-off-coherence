# 146 · 只在互补素数位置做反射修正

2026-12-14 · [题面](../README.md) · [Lean](../lean/SparseReflect.lean) · [主弧差](144-triangle-mask.md) · [截平](139-local-root.md)

沿用 144 的 $`P_n,a,B,D,H,h,L,\tau`$。令 $`Rf(x)=f(n-x)`$，一切有限列在区间外补零。取

```math
 E=B(a,Ra),\qquad c=\frac{D}{E+\sqrt{E^2-D^2}},\qquad b=a-cRa .
```

对充分大的偶数，根式有意义，且

```math
 \boxed{\displaystyle \frac{B(b,b)}{1+c^2}=B(a,a)-D .}\qquad (1)
```

系数只用有限主弧和、素数权平方和与素数差相关，无须中心配对数。假设 Dirichlet GRH，由 139 和 144 得

```math
 \frac{J(n)}n=\frac{B(b,b)}{1+c^2}
  +\tau(2-T_0(Q)-T_0(Q/2))+O(H^{-6}).
```

后两项之和最终为正，故证明 $`B(b,b)\ge -(1+c^2)/1152`$ 即可。这个逐偶数下界尚未证明。

## 1. 差相关给出系数

写 $`\langle f,g\rangle=n^{-1}\sum_x f(x)g(x)`$，$`Kf(x)=(2L)^{-1}\sum_{j=1}^L(f(x+2^j)+f(x-2^j))`$，$`W=\langle Ka,a\rangle`$。有

```math
 E=(1-\tau)\langle a,a\rangle-W,\qquad
 \langle a,a\rangle=H-1+O(H^{-10}),\qquad 0\le W\ll1 .
```

第二式由 [001](001-multiples-of-six.md) 的素数定理分部求和。末项逐步用 [003 第 2 节](003-energy.md) 的大筛，差为 $`\pm 2^j`$ 时，每个奇素数上的两个禁类都不同，故每步至多 $`O(n/H^2)`$ 对。于是 $`E=H-1-W+O(1/H)`$。因 $`D=O(h)`$，最终 $`E>|D|`$。

配对换元给出 $`P_{n+r}(Ra,Ra)=P_{n-r}(a,a)`$，正负移位等权才得到 $`B(Ra,Ra)=B(a,a)`$。根式满足 $`2cE=D(1+c^2)`$。展开即得 (1)。若不除分母，等式右侧多出 $`c^2(B(a,a)-D)`$。仅凭 003 和 144 可估成 $`O(h^3/H^2)`$，该界超过截平正修正。

## 2. 支撑和符号

令 $`S=n-P_n`$。$`b`$ 在 $`S`$ 外保留 $`a`$。当 $`D>0`$ 时，扣掉的列非负，且

```math
 \|cRa\|_\infty=\frac D2+\frac{D(1+W)}{2H}
             +O\left(\frac{D(1+D^2)}{H^2}\right).
```

用 $`c=D/(2E)+O(|D|^3/H^3)`$ 和 $`\max a=H+O(H^{-10})`$ 即得，后者由素数定理用于 $`[n-n/H^{11},n]`$。若要求直接得到 [145](145-free-color.md) 的精确匹配，可令

```math
 F=a-\frac b{\sqrt{1+c^2}}
   =\left(1-\frac1{\sqrt{1+c^2}}\right)a+\frac{cRa}{\sqrt{1+c^2}} .
```

第一项系数介于 0 与 $`c^2/2`$，故 $`F`$ 非负，支撑在 $`P_n\cup S`$，高度 $`D/2+O((D+D^2)/H)`$。若只改一端，$`B(a,a-(D/E)Ra)=B(a,a)-D`$。若 $`D=0`$ 就无须修正，若 $`D<0`$ 则 $`b`$ 在 $`S`$ 上增加，(1) 仍成立。

固定 $`C>0`$。任意非负 $`F`$ 的支撑大小至多 $`Cn/H`$，高度为 $`M`$ 时，有

```math
 2B(a,F)-B(F,F)\le 2M(1+O(H^{-10}))+CM^2/H .
```

线性项舍去非正移位，二次项舍去非正中心，每个移位至多计入整个支撑。故匹配正的 $`D`$ 至少需要高度 $`D/2-O(DH^{-10}+D^2/H)`$。下一步计算额外支撑对次项的影响。

## 3. 剩下的比较

在中心一对位置，设两端的原权为 $`x,y`$。新乘积恰为 $`(1+c^2)xy-c(x^2+y^2)`$。当 $`D>0`$ 时，孤立素数留下负项，两个位置都是入选素数时，因 $`H/3\le x,y\le H`$ 和 $`c=o(1)`$，乘积为正。仍需比较两种质量。[104](104-pair-cost.md) 和 [105](105-power-sieve.md) 的改权估计限于原素数支撑，不能直接用于新增的位置。

[SparseReflect.lean](../lean/SparseReflect.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.SparseReflect.root、reflect、excess 核验系数和双线性恒等式，normal、budget、pair 核验归一化、常数传递和成对展开。筛估计、渐近式和积分转化为纸面结果。
