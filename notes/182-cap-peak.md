# 182 · 把上限与真实权的差额放到中心配对上

2026-12-16 · [题面](../README.md) · [上篇](181-cap-swap.md) · [Lean](../lean/CapPeak.lean)

[181](181-cap-swap.md) 证明单端测试若太短，比较列的中心配对可以下降固定量。本篇计算最大降幅。真实素数的逐点下界仍待证明。

## 1. 两种尺度的最大降幅

沿用 [180](180-cap-test.md) 的 $`I=[n/(\log n)^5,n]`$、$`S=I\cap\mathbb P`$、$`a_p=\log p`$、$`M=\log n+2`$ 和归一化有序配对 $`F_v`$。两列在 $`S`$ 外补零。固定 $`1\le C\le4`$，在 $`X\le n\le2X`$ 上令 $`H=\log X,h=\log H,Y=e^{Cg}`$。取偶数中心与 $`0\le b_p\le M`$，要求

```math
 E_Y(b)\ll_A XH^{-A}\quad(\text{每个固定 } A>0),\qquad
 \max_{0<|v-n|\le\sqrt n}|F_v(b,b)-F_v(a,a)|=o(1).
```

这里 $`E_Y`$ 测试每个模数下的所有区间和剩余类，见 181 式 (1)。令 $`\lambda=\max(0,\log(C/2))`$，在允许的序列上有

```math
 \sup\limsup_{X\to\infty}\big(F_n(a,a)-F_n(b,b)\big)
 =\begin{cases}
 6 &g=h/10,\ \text{不限截尾},\\[2pt]
 6(1-\lambda+\lambda^2/2)&g=2h(\log\log h-2)/\log h,\ \Delta(n)\le C_0 .
 \end{cases}\qquad (1)
```

其中 $`C_0>0`$ 固定。第二行达到上界时还能取 $`\Delta(n)=o(1)`$。上界只需 $`E_Y=o(X/H)`$。构造下界用 181 选出的尺度。

## 2. 为什么出现 6

记 $`d_p=M-a_p,e_p=M-b_p`$。由素数定理和 $`q=1`$ 的测试，

```math
 \frac Mn\sum_{p\in S}e_p=\frac Mn\sum_{p\in S}d_p+o(1)=3+o(1).
```

确实，写 $`L=\log n`$，则 $`\pi(n)=n/L+n/L^2+o(n/L^2)`$ 且 $`\vartheta(n)=n+o(n/L)`$。删去下端的损失趋零。记 $`P_n=\{p\in S:n-p\in S\}`$。上限列与真权之差由 [180 式 (1)](180-cap-test.md) 取长筛限得 $`o(1)`$。利用配对的对称性，

```math
 F_n(a,a)-F_n(b,b)=
 \frac{2M}n\sum_{p\in P_n}e_p
 -\frac1n\sum_{p\in P_n} e_p e_{n-p}+o(1).\qquad (2)
```

这就给出 6。只要配对上 $`\max e_p/M=o(1)`$，第二项便趋零。

对第二种尺度且 $`C>2`$，还可扣掉必然落在非配对处的差额。取不整除 $`n`$ 且 $`\ell\le\sqrt Y`$ 的素数，记 $`\pi_\ell=1/(\ell-1)`$。由 Mertens 乘积及 [044 式 (1)](044-prime-tail.md) 对 $`n/\varphi(n)`$ 的上界，

```math
 \sum\pi_\ell\ge
 \log\left(\prod_{\ell\le\sqrt Y}(1-1/\ell)^{-1}\bigg/\frac n{\varphi(n)}\right)
 \ge\lambda-o(1).
```

逐个取到总和 $`u`$ 首次达到 $`\lambda`$，不够就全取。因 2 整除 $`n`$，有 $`\lambda-o(1)\le u\le\lambda+1/2`$。设 $`N_p`$ 计所取素数中整除 $`n-p`$ 的个数。配对处 $`N_p=0`$。用

```math
 \mathbf1_{N_p=0}\le 1-N_p+\binom{N_p}2 .
```

右边每个单项或交叉项的模数均不超过 $`Y`$，各用一次。以 $`Me_p/n`$ 加权后，先由测试换成 $`Md_p/n`$，再由 Siegel–Walfisz 和分部求和，所得上界为

```math
 (3+o(1))\left(1-u+\sum_{\ell<\ell'}\pi_\ell\pi_{\ell'}\right)+o(1)
 \le 3(1-\lambda+\lambda^2/2)+o(1).
```

这里只用固定对数幂以内模数，各命中条件在单位类中占 $`1/\varphi(q)`$。最后一步用 $`u+\lambda\le2\log 2+1/2<2`$。代入 (2) 即得上界。

## 3. 保持一次和三次命中概率

写 $`Q=\exp(H^{1/5})`$。按 181 第 5 节选好倍数，把要求全部整除 $`n`$ 的小素数界改成

```math
 y_*=\begin{cases}
 \min(Y,H^{1/5}/h)&\text{不限截尾},\\[2pt]
 e^g&\text{截尾有界}.
 \end{cases}
```

两种连乘积均为 $`Q^{o(1)}`$。仍可要求 $`\sum_{\ell\mid n,\ \ell>y_*}1/\ell=o(1)`$，故 $`\mathfrak S(n)\sim e^\gamma\log y_*`$。在 $`y_*<\ell\le Y,\ \ell\nmid n`$ 中按 $`\ell\le\sqrt Y`$ 和 $`\ell>\sqrt Y`$ 分成左右两块。左块的 $`\sum\pi_\ell`$ 分别趋于 0 和 $`\lambda`$。第一种尺度即使 $`C=4`$，左块也仅从 $`H^{1/5}/h`$ 到 $`H^{1/5}`$，倒数和仍趋零。两块总和有界。

把 $`\ell\mid n-p`$ 称为命中。基准概率 $`\mu`$ 由各素数独立以概率 $`\pi_\ell`$ 命中给出。这是素数 $`p`$ 取均匀单位类的模型。每个 $`q\le Y`$ 至多含三个不同的上述素因子，右块至多一个，因为最终 $`y_*^4\ge Y`$。因而只需在左块保持三阶及以下命中概率，右块保持一阶，再使两块独立。

分别在一块上记 $`u=3`$ 或 $`1`$，$`\Lambda=\sum\pi_\ell`$，$`\pi_A=\prod_{i\in A}\pi_i`$。取 $`z=\log h`$，$`m=\lfloor\sqrt h\rfloor`$。先给各集合分配独立概率 $`z\pi_i`$ 所得分布的 $`z^{-u}`$ 倍，只保留大小不超过 $`m`$ 的集合。对每个大小为 $`u`$ 的 $`A`$，包含它的质量介于

```math
 (1-\epsilon)\pi_A\quad\text{与}\quad\pi_A,\qquad
 \epsilon=\frac{z\Lambda}{m-u+1}=o(1)
```

之间，因为给定命中 $`A`$ 后其余命中数的期望至多 $`z\Lambda`$。将不足部分加在集合 $`A`$ 本身。

右块到此已满足边缘条件，非空质量至多 $`1/z+\epsilon\Lambda=o(1)`$。左块还要补两层。

* 每对 $`D`$ 的现有命中质量至多 $`(1/z+\epsilon\Lambda)\pi_D`$。对每对补至 $`\pi_D`$，只加在这对本身。
* 单点 $`i`$ 在至少两次命中的部分所占质量至多 $`\sum_{j\ne i}\pi_i\pi_j\le\Lambda\pi_i`$。另计初始单点原子，总量至多 $`(\Lambda+z^{-2})\pi_i`$。因 $`\Lambda\le\log 2+o(1)`$，可补至 $`\pi_i`$。

最后把两块各自的剩余质量给空集。左块三次及以上命中对二阶矩 $`\mathbb E\binom N2`$ 的贡献只有 $`O(\Lambda^2/z+\epsilon\Lambda^3)=o(1)`$，由补对之前的界得到。因此左块非空质量为 $`\Lambda-\Lambda^2/2+o(1)`$，其中用到 $`\sum\pi_\ell^2=o(1)`$。剩余质量为正。

记两块的新乘积概率为 $`\nu`$，空集质量为 $`\alpha`$。它在两种情形分别趋于 1 和 $`1-\lambda+\lambda^2/2`$。令 $`f(A)=\nu(A)/\mu(A)`$ 于非空集，$`f(\varnothing)=0`$。每一块的基准原子至少为常数乘 $`\pi_A`$，放大后的初始质量至多 $`z^m\pi_A`$，单个补入量至多 $`\pi_A`$。故 $`\|f\|_\infty\ll(1+z^m)^2=H^{o(1)}`$。

## 4. 用真实素数对替代空集

设 $`\delta=\exp(-g^{1/3})`$，$`J=[\delta n,(1-\delta)n]`$，$`r=n-p`$，$`A(r)`$ 为命中集合。令 $`P(r)=(\log r)\mathbf1_{r\ \mathrm{prime}}`$。在 $`S\cap J`$ 取

```math
 b_p=M-d_p\left(\alpha\frac{P(r)}{\mathfrak S(n)}+f(A(r))\right).
 \qquad (3)
```

其余保持 $`b=a`$。两项支撑不交，$`d_p\le 2+g^{1/3}`$，且 $`\log y_*\gg g`$，故 $`0\le e_p=o(M)`$ 一致成立。$`C=1`$ 时两块为空，(3) 只剩素数项。

对给定 $`p`$ 的单位剩余类，模数中的素数幂只固定相应的命中或未命中。按 [181 式 (4)](181-cap-swap.md) 双区间版，$`P(r)/\mathfrak S(n)`$ 相对于单端素数主项的比值为

```math
 \mathbf1_{\text{无固定命中}}\prod_{\ell\mid q,\ \ell\text{ 在两块内}}(1-\pi_\ell)^{-1}.
```

这正是 $`\mathbf1_{A=\varnothing}/\mu(\varnothing)`$ 在已知坐标下的条件均值。其余模素因子都整除 $`n`$，没有局部代价。新旧分布的每个可见模式概率相同，由容斥从已匹配的命中概率得到。因此括号的条件主项为 1。

为核对误差，在 $`f`$ 的非空原子上去掉已被 $`q`$ 固定的坐标。对尚未固定而须命中的集合 $`B`$，在 $`j=\lceil h^2\rceil`$ 层截断其余坐标的不命中容斥。主项余量相对于单端主项至多

```math
 \pi_B\frac{(\Lambda_{\rm left}+\Lambda_{\rm right})^{j+1}}{(j+1)!}.
```

相容原子求和有 $`\sum_B\pi_B=O(1)`$。乘 $`\|f\|_\infty`$ 后仍节省任意固定对数幂。所用项数及模数至多 $`Y^{2m+j+O(1)}=Q^{o(1)}`$，故 181 式 (3) 足以逐项求和。再用 $`d_p/\log p`$ 分部求和，取任意子区间仍一致。非单位类没有这些大素数。按 181 式 (1) 加总，得到所需的 $`E_Y`$ 界。

## 5. 中心和移位

$`J`$ 内 $`Me_p/n`$ 的总和趋于 3，因为区间外真实差额由素数定理至多 $`O(\delta h)=o(1)`$。同样单独对 (3) 第一项求和，得它贡献 $`3\alpha+o(1)`$，恰落在 $`P_n`$ 上。第二项在配对处为零。由 (2) 得降幅 $`6\alpha+o(1)`$。

在非中心处用 $`|b_pb_s-a_pa_s|\le M(|b_p-a_p|+|b_s-a_s|)`$。改动中至多 $`H^{o(1)}`$ 的部分，按二元上筛贡献 $`O(H^{-1+o(1)}h)`$。剩下的部分要求 $`p,n-p,v-p`$ 同为素数，三者均大于 $`n^{1/40}`$。由 [177 第 2 节](177-half-mask.md) 的三禁类计数，贡献 $`O(h^3/H)`$。这对所有所列移位一致。于是 (1) 成立。

[CapPeak.lean](../lean/CapPeak.lean) 的 `missing`、`trim`、`fill`、`marginal`、`hitMass` 已在 Lean 4.36.0 与 [009](009-marks.md) 的 Mathlib 中严格核验，仅用标准三公理范围。它们分别检查二阶容斥不等式、截取后代价、补差、线性合并及对合配对的二次项。分布构造、素数估计和极值结论是纸面证明。
