# 217 · 固定短除数和一个三进矩阵

2026-12-16 · [题面](../README.md) · [奇数层](216-signed-layer.md) · [Lean](../lean/TernaryPair.lean)

[214](214-exterior-pole.md) 用不同矩阵的对数读数恢复双合数层。[216](216-signed-layer.md) 显示某些奇数层的补偿随尺度移动。这里重新选取幅度，用素因子数对 2 的余数合并所有层。只在 3 处读一次，所有和数共用两个线性除数和，截点与位置无关。得到的秩条件仍待证明。

## 1. 先把主项抵消放进符号列

沿用 [016](016-paired.md) 的 $`P(x)=\mathbf1_{x\ {\rm prime}}\log x`$ 和

```math
 W(x)=\mu^2(x)\sum_{d\mid x}\mu(d)(\log x-2\log d)_+,\qquad
 V(x)=\lambda(x)W(x)=W(x)-2P(x).
```

等号用互补除数配对。对平方自由且有奇数个素因子的合数，正部的绝对值部分在互补项间抵消，线性部分因至少有两个素因子也为零。这里绕开了将原权逐层截断的问题，未断言原权可无代价删层。

设 $`H=\log n,\ h=\log H`$，$`U`$ 为题面全部移位和数，$`N=|U|=2L_n`$。记 $`\mathcal D_n F=F(n)-N^{-1}\sum_{w\in U}F(w)`$。由 016 式 (2)、(3) 及 [202 式 (4)](202-sieve-end.md) 的截尾量 $`\Delta(n)`$，

```math
 \frac{J(n)}n=\Delta(n)+\frac1{4n}\mathcal D_n (V*V)(w)+o(1).
 \qquad (1)
```

这里卷积按正整数计算，$`w/n=1+O(n^{-1/2})`$ 的差异可由二元上筛吸收。

## 2. 所有平移共用两个短和

本篇重选

```math
 v=h^{60},\quad Z=n^{1/v},\quad \delta=H^{-1/4},\quad
 D=n^{1/2-\delta}.
```

令 $`\mathcal E`$ 为不超过 $`D`$ 的粗数（无不超过 $`Z`$ 的素因子），含 1。定义

```math
 B(x)=\sum_{d\in\mathcal E,\ d\mid x}1,\qquad
 C(x)=\sum_{d\in\mathcal E,\ d\mid x}\mu(d)(H-2\log d).
```

保留 $`x+y=w`$ 且两端均粗、平方自由、至少 $`n/H^{40}`$ 的行。还要求两端都没有位于 $`(D,\sqrt{2n}]`$ 内的除数。以下星号表示保留行。由 [198 第 1 节](198-short-rank.md) 的互补分解，此时

```math
 B(x)=2^{\omega(x)-1}\equiv-\lambda(x)\pmod 3,\qquad
 |C(x)-W(x)|\le 40h\,\tau(x).
```

保留行的粗性和平方自由性仍需单独检查。最后的除数带可以不加检查，在下面归一化的读数中仅增加 $`o(1)`$ 的误差。对每个和数一致有

```math
 (V*V)(w)=\sum_{x+y=w}^{*} C(x)C(y)\lambda(x)\lambda(y)+o(n),\qquad
 \sum_{x+y=w}^{*}|C(x)C(y)|\ll nh.\qquad (2)
```

核对绝对误差如下。

1. 由 [017 式 (1)](017-absolute.md) 取参数 $`51/50,1/40`$，不粗行的绝对代价至多 $`O(n\mathfrak S(w)v^{-1/40})=o(n)`$，全部绝对质量 $`O(nh)`$。平方自由条件已有。短端点用 $`|W(x)|\ll H\tau(x)`$、两次 Cauchy 和 $`\sum_{x\le2n}\tau(x)^4\ll nH^{15}`$，代价 $`O(nH^{2+15/2-20})`$。该矩界也可由逐素数比较 $`\tau^4\le\tau_{16}`$ 后调和求和得到。
2. 在未删除数带的双粗平方自由行上，用 $`\nu=H^2/n`$ 乘计数。对任意固定 $`j`$ 有 $`\nu(\tau(x)^j+\tau(y)^j)\ll_j h^{O_j(1)}`$，且 $`\nu(1)\ll v^2 h`$。为此在 [202 式 (3)](202-sieve-end.md) 取筛限 $`Z`$，首组偶阶换成 $`2\lfloor v/32\rfloor`$，模数乘积小于 $`n^{1/5}`$，单类计数上界为
   $`O(nv^2 h/(q H^2)+n^{1/5})`$，其中 $`q`$ 粗。若 $`\omega(x)=r`$，取最小 $`l=\lfloor r/8\rfloor`$ 个素因子，其积 $`q\le(2n)^{1/8}`$。所有这类 $`q`$ 的倒数和至多 $`(\log v+O(1))^l/l!`$。乘 $`2^{jr}`$ 后求和给出所需固定次幂，取整误差因 $`2^{j(v+1)}=n^{o(1)}`$ 仍可略。另一端相同。
3. 除数带内粗数的倒数和 $`\ll v\delta`$。按二进段对粗数作同一分组上筛，每段上端 $`T`$ 时数目 $`\ll Tv/H`$，段数 $`O(1+\delta H)`$。在第二步单类估计中对带内除数求和，得到坏行的 $`\nu`$ 质量 $`O(v^3 h\delta+H^2 n^{-3/10})`$。由 Cauchy 和第二步四次矩，坏行中 $`|W W|`$ 或 $`|C C|`$ 之和均为 $`o(n)`$。其余行将两个 $`W`$ 换成 $`C`$ 的归一化代价至多 $`O((h/H)\nu(\tau(x)\tau(y)))=o(1)`$。这就证明 (2)。

## 3. 只需一个三进局部值的下界

令 $`K=h^{124}/H^2`$，对每个保留行取

```math
 m=\lfloor K|C(x)C(y)|\rfloor,\qquad
 s=\mathrm{sgn}(C(x)C(y))\begin{cases}1&w=n,\\-1&w\in U.\end{cases}
```

中心复制 $`Nm`$ 次，每个移位复制 $`m`$ 次。零份时略去。取所有行向量 $`(B(x)B(y)+s,3)`$ 的直和为 $`T`$，行数 $`b`$，模 3 秩 $`r`$。每个向量独占两列。设 $`L`$ 是 3 处两点距离 1、尺度 1 的局部值取指数，空矩阵约定为 0。由 [OpenAI 12 月 14 日稿的矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，

```math
 L=r+(b-r)/3,\qquad
 \boxed{\frac{J(n)}n=\Delta(n)+\frac{3L-2b}{4nNK}+o(1).}\qquad (3)
```

确实，非零 Smith 项为 1 或 3，前者恰在 $`\lambda(x)\lambda(y)=s`$ 时发生。因此 $`3L-2b=2r-b`$ 逐份计入 $`s\lambda(x)\lambda(y)`$。每个和数的舍入代价至多 $`O(v^2 h/(H^2 K))=O(h^{-3})`$。由 (2)，

```math
 b\ll nNKh\ll nh^{125}/H=o(n).
```

所需结论可化为对某个固定 $`\eta>0`$ 逐大偶数证明

```math
 L\ge \frac{2b+4nNK(-1/1152-\Delta(n)+\eta)}3 .\qquad (4)
```

## 4. 原始输入的平移结构

令 $`U_1`$ 表示平移一步。整数列 $`B`$ 和实列 $`C`$ 在所有整数位置上都被同一算子消去，

```math
 \prod_{d\in\mathcal E}(1-U_1^d),\qquad
 \sum_{d\in\mathcal E}d\le D^2=n\exp(-2H^{3/4}).
```

这是因为每个除数列都有其自身的周期。反射列也满足同一递推。与 [198](198-short-rank.md) 相比，这里不要求一个输入端是素数，也没有随行调整的平方根截点。递推只用于未筛的原始列。乘两列、取符号或只留粗数后，不能直接沿用它。下一步检验模 3 下两端相乘的频率是否有足够多的实际抵消。

[TernaryPair.lean](../lean/TernaryPair.lean) 按 [009](009-marks.md) 严格通过 10 条有限声明，仅标准三公理。覆盖模 3 符号、秩计数的有限求和、主项代数与充分条件。筛估计、矩阵应用与渐近归约为纸面证明。式 (4) 及原命题待证。
