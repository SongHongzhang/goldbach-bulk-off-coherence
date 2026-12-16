# 326 · 给大真素因子分配移位次数

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightWeight.lean)

[325](325-height-gram.md) 表明原列上的正负部分不能分开粗估。这里把每个大真素因子的权换成一个整数矩阵的幂。所有素数作用在同一个小空间里，乘积的指数相加。用两种方法处理合数行，分别估计完全压低它们的代价，以及保留公共项所需的修正。

沿用 [320](320-height-residue.md) 和 [324](324-height-sample.md) 的符号。记 $`D=\log(2n),\ H=\log n,\ h=1+\log H,\ Y=n^{1/h},\ z=(n+\sqrt n)/3`$。令 $`q\in S,\ w\in\{n\}\cup V,\ d=w-q`$，$`L_Y(d)`$ 为 $`d`$ 的全部不超过 $`Y`$ 的素因子按重数相乘所得的数。取

```math
 P(d)=\prod_{Y< p\le z}p^{v_p(d)} .
```

这里及下文积或和中的 $`p`$ 都为素数。若 $`d`$ 为素数，则 $`P(d)=1`$。若为合数，则 $`P(d)=d/L_Y(d)`$。只用整除投影就能实现下文的操作，不必预先区分两种情形。

## 1. 先求逐行压低的代价

取任意 $`1\le\omega\le h`$，$`\delta=\log(H\omega)/H`$。一致有

```math
 \sum_{q\in S} L_Y(w-q)^\delta\ll n/H . \qquad (1)
```

在素数幂上取 $`g(p^a)=p^{a\delta}-p^{(a-1)\delta}`$，$`a\ge1,\ p\le Y`$，其他素数的正次幂取零，乘法延拓，$`g(1)=1`$。则左侧权为 $`\sum_{l\mid d}g(l)`$。对 $`s=0,8h/H`$ 都有

```math
 \sum_l \frac{g(l)l^s}{\varphi(l)}
 =\prod_{p\le Y}\left(1+
 \frac{(p^\delta-1)p^s}{(p-1)(1-p^{\delta+s-1})}\right)\ll1 .
```

因 $`Y^{\delta+s}=O(1)`$，乘积对数为 $`O(\delta\sum_{p\le Y}(\log p)/p)=O(1)`$，见 [003](003-energy.md)。对 $`l>n^{1/4}`$ 用 $`2n/l`$ 个倍数及第二个界，得 $`O(ne^{-2h})`$。其余模数上，既约类的主项合计 $`O(n/H)`$。由 [Bombieri–Vinogradov 定理，第 9.2 节](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12) 和分部求和，总误差小于任意固定对数负幂乘 $`n`$，因为 $`g(l)\le l^\delta\le H^2`$。非既约类至多一项，代价 $`O(n^{1/4}H^2)`$。这证明了 (1)。

置 $`b=\lceil4h\rceil`$，设 $`C`$ 在 $`b`$ 个标准基上依次向前移一位，最后一位回到首位时乘 2。故 $`C^b=2I`$。对每行取块 $`C^t`$，其中

```math
 t=\sum_{Y< p\le z}v_p(d)\lfloor b\delta\log_2 p\rfloor .
```

若 $`t=jb+k,\ 0\le k<b`$，该块只有 $`b-k`$ 个 $`2^j`$ 和 $`k`$ 个 $`2^{j+1}`$ 非零项，行列互异。用 [OpenAI 12 月 14 日稿的两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，固定距离 1，2 处尺度 1，局部值的指数除以 $`b`$ 等于 $`2^{-j}(1-k/(2b))`$。直和后这些读数相加。

每行计重数最多 $`D/\log Y\le2h`$ 项。故 $`t/b`$ 与 $`\delta\log_2 P(d)`$ 相差至多 $`1/2`$，非零项大小均为 $`O(H\omega)`$。素数行的读数是 1，合数行合计由 (1) 至多

```math
 \ll \sum_{q\in S}(2/n)^\delta L_Y(w-q)^\delta
 \ll n/(H^2\omega).
```

因此只需让 $`\omega`$ 任意缓慢地趋于无穷，就能在原题所需精度上删掉合数读数。若此种每列只有一个非零二幂项的可逆方块最大项为 $`O(H)`$，每个合数行读数至少为常数除以 $`H`$。合数行数 $`\sim n/(2H)`$，不能直接得到 $`o(n/H^2)`$。这个限制允许扣去公共项后另作比较。

## 2. 每行至多绕一圈

仍用同一 $`b,C`$，但对每个 $`Y<p\le z`$ 独立取整数 $`a_p`$，在 $`b\log p/(2D)`$ 的上下两个相邻整数之间随机舍入，保持期望不变。所有 $`w,q`$ 共用一次选择。用新指数

```math
 t(d)=\sum_{Y< p\le z} a_p v_p(d),\qquad
 0\le t(d)\le b/2+2h\le b .
```

即对每个 $`p^j\mid d`$ 在该坐标块乘一次 $`C^{a_p}`$。最后只有 1 和 2 两种非零项。令 $`U(w)`$ 为全部块的局部值取指数再除以 $`b`$，则

```math
 U(w)=|S|-\frac1{2b}\sum_{q\in S}t(w-q)
     =|S|-\frac1{4D}\sum_{q\in S}\log P(w-q)+o(n/H^2). \qquad (2)
```

第一式精确。第二式以趋于一的概率对全部和数同时成立。事实上令 $`c_p(w)=\sum_{q\in S} v_p(w-q)`$，则 $`c_p(w)\le\sum_{j\ge1}2n/p^j\ll n/Y`$，且 $`\sum_p c_p(w)\le2h|S|`$。故未除以 $`2b`$ 的舍入误差方差至多 $`\sum_p c_p(w)^2\ll nh|S|/Y`$。在阈值 $`n/H^3`$ 用 Chebyshev 不等式，再对 $`O(H)`$ 个和数取并集即可。这里的概率只用于得到可共用的整数系数。

## 3. 只需素数幂上的小端分布

定义

```math
 T(w)=\sum_{\substack{p\le Y\\p\mid w}}\frac{p\log p}{(p-1)^2},
 \qquad T_*=\sum_{p\le Y}\frac{p\log p}{(p-1)^2}.
```

则

```math
 \sum_{q\in S}\log L_Y(w-q)=|S|(T_*-T(w))+o(n/H).
```

逐项展开为 $`(\log p)\mathbf 1_{q\equiv w\bmod p^j}`$。模数至多 $`n^{1/4}`$ 时同第 1 节，单位类主项为 $`|S|/\varphi(p^j)`$，可由模 1 的估计将素数积分换成 $`|S|`$。非单位类只有 $`q=p`$ 可能。更高幂的计数及对应主项用几何级数求尾，合计 $`O(Y n^{3/4}H^2)`$ 即够。最后用 $`\sum_{j\ge1}1/\varphi(p^j)=p/(p-1)^2`$。

将所有分母一并写成

```math
 \log P(d)=\log d-\log L_Y(d)-\mathbf1_{d\ \mathrm{prime}}\log d.
```

设 $`\Delta`$ 表示中心减移位平均，$`r_w`$ 是 $`d`$ 为素数的行数。第一项求和后取差仅为 $`O(|S|/\sqrt n)`$。最后一项的 $`\log d`$ 换成 $`D`$ 只损失 $`O(nh/H^2)`$，用 003 的素数配对上界即可。由 (2) 得

```math
 4\Delta U=\Delta r-\frac{|S|}D\Delta T+o(n/H^2).
```

写 $`B=2H^2|S|/n`$，$`A`$ 为实际主弧差除以 $`n`$。依 [320 第 1 节](320-height-residue.md) 恢复有序配对，并扣主弧和截平误差，得

```math
 \boxed{\frac{J(n)}n=\frac{8H^2}{n}\Delta U+
             \frac B D\Delta T-A+o(1).} \qquad (3)
```

## 4. 比较留下的任务

逐充分大偶数，若能在固定正比例的舍入选择上证明 (3) 右边去掉误差项后至少为 $`-1/2304`$，就能推出原题。所有整数矩阵只用同一循环移位和各个大真素数幂的整除投影。与第 1 节相比，保持非零项有界付出了小素因子修正 $`\Delta T`$，不能忽略它。下一步检验各个移位对应的整除投影之间能否先提取公共部分，再对剩余量作有向比较。

[HeightWeight.lean](../lean/HeightWeight.lean) 严格核验十三条有限声明，限标准三公理子集，涉及除数展开、局部乘积、取整、块读数与有向差代数。矩阵公式、解析估计、概率和整体归约为纸面证明。尚未得到 (3) 所需的独立下界，原命题未证。
