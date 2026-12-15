# 221 · 在实际区间同时删去全部短除数列

2026-12-16 · [题面](../README.md) · [完整周期](220-rough-atom.md) · [Lean](../lean/FareyCut.lean)

沿用 [217](217-ternary-pair.md)，令 $`G=2P-W=-V`$。这次在实际区间 $`I=\{1,\ldots,w-1\}`$ 上作正交投影，内积为计数求和。$`w`$ 取中心或任一移位，$`A>0`$ 任意固定。取任意至多 $`H^K`$ 个整数构成的集合 $`T`$，$`K`$ 固定。令

```math
 U_T=\mathrm{span}\{\mathbf1_{d\mid x-t}:d\in\mathcal E,\ t\in T\}.
```

对一切这样的集合，无条件有

```math
 \boxed{\|\Pi_{U_T}G\|_2^2\ll_{A,K}nH^{-A}.} \qquad (1)
```

这允许同时放入原始实列 $`B,C`$ 及题面全部反射列，也允许任意重配短除数系数。若只取 $`T=\{0,w\}`$，还可去掉模数的粗性限制，允许所有 $`d\le D`$。若假设 Dirichlet GRH，(1) 对所有分母不超过 $`D`$ 的加性频率张成的空间也成立。

特别地，以 $`G^\perp=G-\Pi_{U_T}G`$ 代换后，

```math
 (V*V)(w)=\sum_{x\in I}G^\perp(x)G^\perp(w-x)+O_{A,K}(nH^{-A}). \qquad (2)
```

这是因为 $`\|G\|_2^2\ll nH^5`$，用 $`|G(x)|\ll H\tau(x)`$ 就够。若 $`w-T=T`$，反射保持该空间，两个交叉项各自为零，误差就是投影自身的反射内积。需要时把 $`w-T`$ 也放入即可。

## 1. 从整除列到分母块

记 $`e(t)=\exp(2\pi i t)`$，$`c_q(x)=\sum_{a\bmod q}^*e(ax/q)`$ 为 Ramanujan 和。因 $`d\mathbf1_{d\mid x}=\sum_{q\mid d}c_q(x)`$ 且模数集对取因子封闭，可改用 $`c_q(x-t)/\sqrt{\varphi(q)}`$。每列在既约频率坐标中的长度为 1。对每个分母先将相同余类合并。

分母至多 $`D`$ 的不同既约频率圆周间距至少 $`D^{-2}`$。将这些指数列的 Gram 矩阵除以 $`|I|`$，非对角部分各行绝对和 $`\ll D^2 H/n=o(1)`$，按距离排列并求几何和即可。因此从频率系数到区间向量，平方长度乘 $`|I|(1+o(1))`$，对任意系数一致。

在频率坐标的同一分母块，归一化平移列的内积为 $`c_q(t-t')/\varphi(q)`$。写 $`m=q/(q,t-t')`$，该比值为 $`\mu(m)/\varphi(m)`$。不同余类时，粗模数给出上界 $`1/(Z-1)`$，乘 $`H^K`$ 仍趋零。若只取 $`0,w`$ 但允许任意模数，还要注意 $`m=2`$ 给负的同一列，应将其删去一条。其余不同余类的内积绝对值至多 $`1/2`$。故三种空间均有基，使区间 Gram 矩阵的最小特征值至少为 $`n/3`$。由此，只需将与基列内积的平方和估至 $`O_A(n^2 H^{-A})`$，对多项式个平移可先加大 $`A`$。

## 2. 互补除数权的所有短频率

写 $`\widehat f(a/q)=\sum_{x\in I}f(x)e(ax/q)`$。无条件有

```math
 \sum_{q\le D}\sum_{a\bmod q}^*
 \left|\widehat W(a/q)-2|I|\frac{\mu(q)}{\varphi(q)}\right|^2
 \ll_A n^2H^{-A}. \qquad (3)
```

先把 $`\mu^2(x)`$ 展开到 $`r\le H^J`$ 的 $`\mu(r)\mathbf1_{r^2\mid x}`$。遗漏位置至多 $`O(n/H^J)`$，逐点误差 $`\ll H\tau(x)^2`$。用 Cauchy 与 $`\sum_{x\le 2n}\tau(x)^8\ll nH^{255}`$，平方和至多 $`O(nH^{130-J/2})`$。取充分大的 $`J`$ 后由第 1 节 Gram 上界可忽略。

对截断和，写平方自由短除数 $`d=hb`$，此节 $`h=(d,r)`$，$`(b,r)=1`$。求和位置是 $`s=[r^2,d]=r^2b`$ 的倍数。把

```math
 \sum_{\substack{x\in I,\ s\mid x\\x\ge d^2}}
 \log(x/d^2)e(ax/q)
```

换成 $`\mathbf1_{q\mid s}s^{-1}\int_{d^2}^{w-1}\log(t/d^2)\,dt`$，空区间计零。由分部求和，误差为 $`O(H)`$ 乘以下因子。若 $`q\mid s`$ 取 1，否则取 $`\|as/q\|^{-1}`$，双竖线为到整数的距离。写 $`q'=q/(q,r^2)`$，随 $`b`$ 在完整的 $`q'`$ 段变化，因子总和 $`\ll q'\log(2q')`$。故对每个频率，全部取整误差 $`\ll\sqrt n H^{O_J(1)}`$，这里可对 $`b`$ 放宽到 $`\sqrt{2n}`$。因 $`D^2/n=\exp(-2H^{3/4})`$，平方累加后足够。

主项要求 $`q'\mid b`$，所以只留平方自由且与 $`r`$ 互素的 $`q'`$。在积分内，令 $`b=q'c`$，密度为

```math
 \sum_r\frac{\mu(r)\mu(q')}{r^2q'}
 \sum_{h\mid r}\mu(h)
 \sum_{\substack{c\le X\\(c,rq)=1}}\frac{\mu(c)}c\log(X^2/c^2),
 \qquad X=\frac{\sqrt t}{h q'} .
```

在 $`t\ge n\exp(-H^{3/4})`$ 时，$`\log X\ge 0.4 H^{3/4}`$。[016 式 (5)](016-paired.md) 第一行的证明仍给内和 $`2rq/\varphi(rq)+O_N(H^{-N})`$。具体地，卷积因子在 $`1/\log H`$ 的矩仍只损失固定次对数，超过 $`\sqrt X`$ 的尾部多出 $`\exp(-0.2H^{3/4}/\log H)`$。其余基础和在 $`\sqrt X`$ 以上可省任意次 $`\log X`$。所以主项与 $`h`$ 无关，约去所有 $`r>1`$。小 $`t`$ 区间直接用 $`r^2q'\ge q`$，密度至多 $`H^{O_J(1)}/q`$。加上端点差，积分误差对任意 $`N`$ 为 $`O_{N,J}(nH^{-N}/q)`$。平方后按 $`q`$ 求和即得 (3)。

## 3. 素数权只需哪些输入

先无条件处理平移的 Ramanujan 和。令

```math
 E_d(t)=\sum_{\substack{x\in I\\x\equiv t\bmod d}}P(x)
 -\frac{|I|}{\varphi(d)}\mathbf1_{(t,d)=1}.
```

由 [205 引用的 Bombieri–Vinogradov 定理](205-mid-marks.md)，$`\sum_{d\le D}\max_t|E_d(t)|\ll_A nH^{-A}`$。非单位类至多含一个素数。若从素数幂版本出发，每个模数付 $`O(\sqrt n H^2)`$ 仍够。另一方面 $`|E_d(t)|\ll nH/d`$。展开 Ramanujan 和后，素数项减去第 2 节主项的一半，在归一化平移列上的误差是

```math
 \frac1{\sqrt{\varphi(q)}}\sum_{d\mid q}d\mu(q/d) E_d(t).
```

主项可在模 $`q`$ 的单位类上取平均核对。未归一化的分子至多 $`O(nH\tau(q))`$。故归一化误差的平方和至多

```math
 \ll nH^2\sum_{q\le D}\frac{\tau(q)}q
       \sum_{d\mid q}d|E_d(t)|
 \ll nH^6\sum_{d\le D}\tau(d)|E_d(t)|
 \ll_A n^2H^{-A}.
```

最后用 Cauchy、上述两个误差界与 $`\sum_{d\le D}\tau(d)^2/d\ll H^4`$。由 (3) 在每个频率块对单位向量取内积，得到 (1)。

若要所有频率，假设 Dirichlet GRH。由 [Gao–Zhao 式 (2.3)](https://arxiv.org/pdf/2104.09909#page=4)，每个本原特征的加权素数和扣去主项后为 $`O(\sqrt n H^2)`$，诱导时删去模数素因子无碍。由乘法特征正交，单位类上的 $`\sum_{t\bmod q}^* |E_q(t)|^2\ll nH^4`$。非单位类合计至多 $`O(H^2)`$，因为只涉及整除 $`q`$ 的素数。再作加法 Parseval，对分母 $`q`$ 的既约频率误差平方和至多 $`O(qnH^4)`$。累加至 $`D`$ 即够。

**边界。** (2) 允许在配对中去掉一整个空间，但未估计正交补内的有向相关。尤其不能把 $`G`$ 换成 217 的实际筛后列再照搬 (1)。下一步检验这个替换对平方投影的影响。

[FareyCut.lean](../lean/FareyCut.lean) 按 [009](009-marks.md) 严格通过 5 条有限声明，限标准三公理。涵盖两个实列的间距、对称矩阵的绝对行和估计、投影能量的标量推断和反射消交叉项。解析估计与复频率应用为纸面证明。原题待证。
