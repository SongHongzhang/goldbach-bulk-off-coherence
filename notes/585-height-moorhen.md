# 585 · 长因子任意赋权时，短素因子给出的逐行色散估计

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightMoorhen.lean)

[584](584-height-sparrowhawk.md) 要求两枚标记的乘积不能过大。现在将右端分成一长一短，素数标记可以藏在任意长权中。关键是两次命中相减后，在模逆的分子保留两个短素数之差。

## 1. 引理

沿用 [575](575-height-auklet.md) 的尺度与粗数指示 $`R`$，将指示延拓到非零负数，取绝对值判定。设 $`X/3\le v\le3X`$ 为整数，$`m\asymp M`$ 为正整数，$`p\asymp P,\ n\asymp N`$ 为素数，区间均取左端到两倍左端，并要求

```math
 Y< p\le X^{0.513},\quad z< n\le X^{0.0015},\quad
 p\nmid v,\quad n\nmid v,\qquad XH^{-B}\ll MN\ll X
```

其中 $`B>0`$ 固定，区间只考虑非空情形。任给模至多一的复系数 $`a_m,b_n`$，对每个固定 $`A>0`$ 有

```math
 \boxed{\sum_p\left|\sum_{m,n}a_m b_n R(v-mn)
 \left([p\mid v-mn]-\frac1p\right)\right|
 \ll_{A,B} XH^{-A}.} \qquad (1)
```

引理不要求 $`v`$ 比两变量乘积小，也不用长权的素数分布。以下使用 [Bettin–Chandee 定理 1](https://arxiv.org/pdf/1502.00769#page=2) 的三线性界，见 [584 第 4 节](584-height-sparrowhawk.md)。色散法可对照 [Fouvry–Radziwiłł 第 3 节](https://arxiv.org/pdf/1811.08672#page=11)。

## 2. 先控制对角

取行系数 $`c_p`$，模至多一，将绝对值转为加权和。记括号为 $`L_p(m,n)`$。因 $`n\nmid v`$，没有 $`mn=v`$，故 $`\sum_p|L_p(m,n)|\ll1`$。用小素数的前 $`k`$ 层容斥和 $`D(m,n)`$ 代替 $`R(v-mn)`$，$`k`$ 取足够大的常数乘 $`h`$ 再取整。固定 $`n`$，相邻层之差的和至多

```math
 O\left(M\frac{(\sum_{\ell\le z}1/\ell)^{k+1}}{(k+1)!}
 +z^{k+1}\right)\ll M H^{-A-5}
```

因为对每个小模数只给 $`m`$ 一个余类。这里及下文 $`\ell`$ 遍素数。所以替代代价足够小。取固定非负光滑 $`\psi`$，支撑在 $`[1/2,3]`$，在 $`[1,2]`$ 上至少一。对长变量用 Cauchy，只需证

```math
 \sum_m\psi(m/M)\left|\sum_{p,n} c_p b_n D(m,n)L_p(m,n)\right|^2
 \ll MN^2 H^{-2A}. \qquad (2)
```

对每个 $`n`$，有 $`\sum_m\psi(m/M)|D(m,n)|^2\ll M H^{O(1)}`$。展开平方，每对除数 $`d,e`$ 至多给 $`O(M/[d,e]+1)`$ 个点，倒数和被 $`\prod_{\ell\le z}(1+3/\ell)`$ 控住，取整项为 $`X^{o(1)}`$。

展开 (2)，记第二对为 $`r,w`$。所有 $`n=w`$ 项的绝对值之和由 $`\sum_p|L_p|\ll1`$ 得 $`O(MN H^{O(1)})`$。所有 $`p=r`$ 项合在一起，对每个 $`p,m`$ 至多一个 $`n`$ 能命中，因为 $`p\nmid v`$ 且 $`2N< p`$。将命中项和平均项分开取平方，前者求和后至多为常数倍的 $`\sum_{m,n}\psi |D|^2`$，后者再多至多 $`O(N/P)`$ 倍，由 Cauchy 得到。交叠部分包含于前述绝对值界。因 $`N\gg z`$，三者合计满足 (2)。

## 3. 两个大模数并作一项

余下 $`p\ne r,\ n\ne w`$。这时才展开两个小筛。固定除数 $`d,e`$，若相容则令 $`D_0=[d,e]`$，合并为 $`m\equiv j\bmod D_0`$。总共 $`X^{o(1)}`$ 种。对 $`m`$ 作 Poisson 求和，两次命中、两种单次命中和常数项的零频相消。后三项的周期至多 $`2D_0P`$，远小于 $`M`$，非零频总计可略。两次命中的余类代表 $`x`$ 满足

```math
 nx\equiv v\bmod p,\qquad wx\equiv v\bmod r,\qquad
 x\equiv j\bmod D_0 .
```

取 $`b=\overline{wD_0p}\bmod nr,\ c=\overline{pr}\bmod D_0,\ l=\bar n\bmod D_0`$。则

```math
 \boxed{\frac{x}{D_0pr}\equiv
 \frac{v}{nD_0pr}+
 \frac{v(n-w)b}{nr}+\frac{(j-vl)c}{D_0}\pmod1.} \qquad (3)
```

当 $`D_0=1`$ 略去末项。乘 $`nD_0pr`$，右侧分子模 $`n`$ 为零，除以 $`n`$ 后模 $`p,r,D_0`$ 分别满足上面三式。这一步只用两个短素数不同且与小筛模数和大素数互素。

## 4. 保留频率平均

固定 $`n,w,d,e`$，并按 $`p,r`$ 模 $`D_0`$ 分组。模数与余类总费用仍为 $`X^{o(1)}`$。Poisson 的非零频率记为 $`k`$，分正负和倍长段 $`|k|\asymp K`$。任取充分小的固定 $`\epsilon>0`$，只须

```math
 K\ll D_0P^2 X^\epsilon/M.
```

这是光滑函数的快速衰减，余项用足够高次分部积分。式 (3) 末项的相位并入频率系数。首项相位和权

```math
 \frac{M}{D_0pr}\widehat\psi\left(\frac{kM}{D_0pr}\right)
 e\left(\frac{kv}{nD_0pr}\right)
```

合并作三次分部求和。各变量依尺度归一后，至多各一次的混合偏导和权本身均为 $`O((M/P^2)X^{O(\epsilon)+o(1)})`$，因为 $`v/(nM)\ll H^B`$。第二项留给三线性估计，变量为 $`wD_0p,nr,|k|`$，参数 $`\pm v(n-w)\ne0`$。互素限制恰去掉 $`p=r`$。参数因子由

```math
 \frac{v|n-w|K}{D_0N^2P^2}\ll X^\epsilon H^B
```

控制。两个稀疏序列的二范数乘积至多 $`O(P)`$。故对固定的短素数对，每段总界为

```math
 \ll X^{O(\epsilon)+o(1)}\frac M{P^2}P\sqrt K
 \left((K(NP)^2)^{7/20}(NP)^{1/4}
 +(K(NP)^2)^{3/8}(KNP)^{1/8}\right).
```

乘 $`O(N^2)`$ 并除以 $`MN^2`$，所得两项除去小幂为

```math
 P^{-1/20}N^{19/20} K^{17/20},\qquad
 P^{-1/8}N^{7/8} K.
```

令 $`a=\log_X P,\ b_0=\log_X N`$。以 $`K\le X^{2a+b_0-1+\epsilon+o(1)}`$ 代入，指数主部分分别为

```math
 \tfrac{33}{20}a+\tfrac95 b_0-\tfrac{17}{20}\le-0.00085,\qquad
 \tfrac{15}{8}(a+b_0)-1< -0.03 .
```

若频率上界小于一则无此项。取足够小的固定 $`\epsilon`$，得到 (2)，再由 Cauchy 得 (1)。

**边界。** 不能让短素数等于一。此时对角没有 $`1/N`$ 的节省，且可能出现 $`mn=v`$。下一步令 $`n`$ 遍历余因子的合格素因子，将重复计数放到长权中，再单独算 (1) 留下的平均项。

Lean 核验 (3) 的整数分子和三处同余、零频相消、平方分拆及指数代数。色散法、Poisson 与三线性估计为纸面证明。
