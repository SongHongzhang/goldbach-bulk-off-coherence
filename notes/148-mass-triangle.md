# 148 · 额外位置怎样降低最优高度

2026-12-14 · [题面](../README.md) · [Lean](../lean/MassTriangle.lean) · [优先位置](147-mirror-quota.md) · [三角形](144-triangle-mask.md)

沿用 147 的记号。取 $`D>0`$，允许奇、偶两种位置，要求非负修正 $`F`$ 满足 $`\Phi(F)=D`$。给定整数配额 $`N`$，令

```math
 q=(N-|P|)/n,\qquad k=2q/3-V,\qquad
 m_0=\frac{D}{U+\sqrt{U^2+kD}}.
```

在 $`0\le q\le1/4`$ 上，支撑大小至多为 $`N`$ 的最小高度满足一致估计

```math
 \boxed{\displaystyle
 m=m_0+O\left(\frac{D^2\sqrt q}{H(1+qD)^{3/2}}\right).}\qquad (1)
```

当 $`q=0`$ 时回到 147 的精确式。若 $`N=\lfloor Cn/H\rfloor`$，固定 $`C>1`$，用 $`|P|/n=1/H+O(H^{-2})`$ 展开得

```math
 m=\frac D2+\frac{DW}{2H}
       -\frac{(C-1)D^2}{12H}
       +O_C\left(\frac{Dh}{H^2}+\frac{D^2}{H^{3/2}}\right).
```

若 $`qD\to\infty`$，则 $`m\sim\sqrt{3D/(2q)}`$。决定过渡的是额外位置的比例乘以主弧差。

## 1. 用质量控制三角形

给定 $`0\le u\le1`$，支撑有限，写 $`r=n^{-1}\sum u`$。证明

```math
 -B(u,u)\le (2/3+O(1/H))r .\qquad (2)
```

取两组三个 $`[0,1]`$ 内的数 $`a_i,b_i`$，和分别为 $`X,Y`$。则

```math
 XY-3\sum_i a_i b_i\le \tfrac23(X+Y).
```

左减右关于每个 $`b_i`$ 仿射，只需验证 $`b_i`$ 都为 0 或 1。$`Y=0,3`$ 时左侧为零。$`Y=1`$ 时左侧至多 $`\min(X,2)`$，$`Y=2`$ 时至多 $`\min(2X,2)`$，均满足上界。

把两列取为 $`u,Ru`$ 在 $`x,x+2^j,x+2^{j+1}`$ 上的值。对全部整数 $`x`$ 求和除以 $`n`$。令

```math
 A_j=\tfrac12(P_{n+2^j}(u,u)+P_{n-2^j}(u,u)),\qquad
 f_j=A_j-P_n(u,u).
```

三条边各出现两个方向，左侧为 $`4f_j+2f_{j+1}`$，右侧为 $`4r`$。对 $`1\le j\le L`$ 相加得 $`3\sum_j f_j\le 2Lr+f_1-f_{L+1}`$。首尾差至多为 $`r`$，再加回 $`\tau P_n(u,u)\le\tau r`$ 即得 (2)。

## 2. 上界与达到上界的构造

令 $`\Psi(M)`$ 是高度至多为 $`M`$ 且满足配额时 $`\Phi`$ 的最大值。对 $`0<M\le H/100`$，由 147 可把最大值点写成 $`M(s+u)`$，其中 $`s=\mathbf1_S`$，$`u`$ 支撑在 $`S`$ 外且 $`r\le q`$。线性项 $`B(a,u)\le0`$。另有

```math
 -B(s,u)\le\langle K\mathbf1_P,u\rangle
 \le(3/H)\|Ka\|_2\sqrt q\ll\sqrt q/H .
```

范数按 $`1/n`$ 归一化。[145 第 1 节](145-free-color.md) 的平方展开在全体整数上同样成立，每一项仍由相同的素数差筛控制。结合 (2) 得

```math
 \Psi(M)=2UM+kM^2+O(M^2\sqrt q/H) .\qquad (3)
```

为证下界，取 $`1\le x< n/2`$ 中前 $`\min(nq,\lfloor(n-2)/4\rfloor)`$ 个偶数。对每个这样的 $`x`$，若 $`x\equiv0\bmod3`$ 就把 $`u(x)`$ 设为 1，否则把 $`u(n-x)`$ 设为 1，其余置零。支撑未超额，质量为 $`q+O(1/n)`$。因 $`u`$ 在偶数上而 $`a,s`$ 在奇数上，两个交叉项都为零。

中心没有配对。每个移位下，左边取值 1 的点除至多 $`O(\sqrt n)`$ 个边界点外都能配到右边的 1，因为 $`3\nmid 2^j`$。反向再计一次，左左或右右配对只可能在中点附近。因此每个移位贡献 $`2q/3+O(n^{-1/2})`$，同时误差也为 $`O(q)`$。取两界的几何平均至多 $`O(n^{-1/4}\sqrt q)`$。这证明了 (3) 的另一方向。

## 3. 从最大值回到高度

由 147 的估计，$`U=1+O(1/H)`$、$`|V|\ll h/H^2`$。用 $`k_\pm=k\pm C_0\sqrt q/H`$ 取 (3) 的上下包络，$`C_0`$ 为足够大的常数。因 $`D\ll h`$，有

```math
 U^2+k_\pm D\asymp 1+qD,\qquad
 \frac{D}{U+\sqrt{U^2+k_\pm D}}\asymp\frac D{\sqrt{1+qD}} .
```

两个根都在所用高度范围内，且各自为相应二次式首次到达 $`D`$ 的正根。最大值达到或超过 $`D`$ 时，将相应列从零连续放大即可取等。因此 $`m`$ 夹在两根之间。相减并将根式差有理化得到 (1)。

[MassTriangle.lean](../lean/MassTriangle.lean) 按 [009](009-marks.md) 的环境严格通过，只用标准三公理。BOC.MassTriangle.affine、triangle、chain 核验仿射插值、六变量不等式和尺度求和，inverse、comparison 核验求根与比较代数。筛、构造和渐近式为纸面推导。偶数位置提供的二次项与真实素数列完全分离，仍须另外控制原题的有向下界。
