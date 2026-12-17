# 622 · 每个合格短素数都有正容量，单位行也能直接筛

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightTattler.lean)

沿用 [621](621-height-waxbill.md)，置 $`w=X^\alpha,\ \alpha=0.013`$。保留 $`z< r\le z^{3/2}`$ 的素数，另允许 $`r=1`$。设 $`r\nmid v`$ 或 $`r=1`$，令

```math
 B_r(rq)=\log q\quad(q>Y\text{ 为素数}),\qquad
 G_w(up)=\log p\quad(u\in\mathcal U,\ p>T\text{ 为素数})
```

在其他位置取零。只用 $`[1,3X]`$。$`G_w=R_w G`$。下文卷积均取在 $`v`$，单位为 $`N_v=v\mathfrak S(v)/r`$。

**纸面定理。** 对每个充分大尺度、每个实际偶数和以及上述每个 $`r`$，

```math
 \boxed{16N_v\le (P+G_w)*B_r\le24N_v,\qquad
 0\le P*B_r\le(4+o(1))N_v,\qquad
 12N_v\le G_w*B_r\le24N_v.} \qquad (1)
```

下界有严格余量。删去 $`q< v/(rH^{10})`$ 的行首只花 $`O(v/(rH^8))`$，其余 $`\log q\sim H`$。故 [620](620-height-honeyeater.md) 的全容量满足

```math
 12\le\frac{H M(s)}{v\mathfrak S(v)
 \sum_{z< r\le z^s,\ r\nmid v}1/r}\le24
```

只要分母非零，不需要假定真实配对同阶。对 $`r=1`$，$`B_1`$ 与 $`P`$ 只差短端。以下直接使用长素数的余类分布，没有把 [585](585-height-moorhen.md) 的短素数取成一。

## 1. 标记模数留在分布水平以内

令 $`y=v-rq`$。先取 $`y,rq\ge v/H^{10}`$，边界费用如上。以 $`\log q`$ 加权，筛去 $`y`$ 的不超过 $`w`$ 的素因子。对 $`l\nmid rv`$ 的素数，命中密度是 $`1/(l-1)`$，因 $`q\equiv v\bar r\bmod l`$。整除 $`rv`$ 的素数不筛，所用区间上 $`q>T`$。筛积为

```math
 \prod_{\substack{l\le w\\ l\nmid rv}}\left(1-\frac1{l-1}\right)
 =(1+o(1))\frac{c\mathfrak S(v)}{\alpha H},\qquad c=e^{-\gamma},
```

由 [575 第 1 节](575-height-auklet.md) 的局部乘积及 Mertens 公式得到。遗漏 $`r>1`$ 至多多出 $`1+O(1/z)`$。

固定小数 $`\eta>0`$，取 $`\theta=1/2-\eta,\ b=0.487-2\eta`$。考察

```math
 R_w(y)\left(\log y-\sum_{\substack{w< l\le X^b\\ l\mid y}}\log l\right). \qquad (2)
```

用 [线性筛定理 2 及习题 1](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/) 的上、下函数 $`F,f`$，本节 $`F`$ 不表示 587 的端点。未标记项取水平 $`X^\theta`$。将标记的 $`\log l/H`$ 按固定细网格分段，右端为 $`d`$ 的段取筛水平 $`X^{\theta-d}`$。比例 $`(\theta-d)/\alpha>1`$。实用时筛界可取 $`w+O(1)`$ 包含端点并微减筛水平，最后取极限。

核对两点适用条件。

- 为满足所引定理对所有素数的密度条件，在被跳过的素数上附加独立事件，奇素数概率 $`1/(l-1)`$，二取 $`1/2`$。把每个样本按有限个事件的联合概率拆开，筛完除以这些事件全未发生的概率。主项恢复原筛积。余项求和和这个除法共至多多出 $`H^{O(1)}`$，由对应两个 Euler 乘积立即得到。
- 实际模数为筛除数或它与 $`l`$ 的乘积，至多 $`X^\theta`$。标记是模数唯一超过 $`w`$ 的素因子，故累计余项可用 [Bombieri–Vinogradov 定理 9.2.1](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12) 对单位类和区间端点的最大值，尺度 $`v/r=X^{1-o(1)}`$。逐模扣素数幂仍有幂次余量。标记乘对数或取 $`\log y=H+O(\log H)`$ 不影响极限。$`l\mid v`$ 的标记无命中，其密度和可略。

除以 $`N_v`$，令尺度趋于无穷，筛误差参数和网格宽度趋零，最后令 $`\eta\downarrow0`$。令 $`t=1/(2\alpha)=500/13`$。对下界，先对正项下筛再对扣项上筛。用 $`\sum_{l\le x}(\log l)/(l-1)=\log x+O(1)`$，得到下界常数

```math
 c\left(\frac{f(t)}{\alpha}-\int_1^{t-1} F(s)\,ds\right)=ct f(t).
```

这是 $`(sf(s))'=F(s-1)`$ 及 $`f(2)=0`$。上界交换两函数，因 $`(sF(s))'=f(s-1)`$ 且 $`2F(2)=2/c`$，得 $`ctF(t)+2`$。同法只筛 $`y`$ 至 $`X^{\theta/2}`$，比例二，乘 $`\log y`$ 给 $`P*B_r`$ 上界常数 $`2/\theta\to4`$。

## 2. 越过平方根的一段

从 (2) 还要扣 $`X^b< l\le T`$ 的素数标记。全部扣完后与 $`P+G_w`$ 的误差只来自 $`y`$ 被某个大于 $`w`$ 的素数平方整除，费用 $`O(XH^2/w)=o(N_v)`$。对上界可不扣这段。

固定 $`l\nmid v`$，写 $`y=lu,\ lu+rq=v`$。参数化如 621，区间长 $`N=v/(rl)`$，取 $`D=\sqrt N H^{-5}`$。在 $`q`$ 上筛至 $`D`$，在 $`u`$ 上只筛至 $`w`$。因 $`l>D`$，每个素数 $`p\le D`$ 的禁根数为

```math
 \rho_p=1+[p\le w,\ p\nmid rv].
```

在 $`p=r`$ 时 $`u`$ 是非零常数，$`q`$ 仍有一根。若 $`l\mid v`$ 则迫使 $`q=l`$，已由端点排除。由 621 得计数上界 $`N/G(D)+O(NH^{-8})`$。

这里需要比只筛 $`q`$ 更大的 $`G`$。将两根处的因子拆成

```math
 \frac2{p-2}=\frac1{p-1}+\frac p{(p-1)(p-2)}.
```

把取第二项的素数乘积记为 $`a`$。剩下的和至少为

```math
 \sum_{\substack{j\le D/a\\(j,a)=1}}\frac{\mu^2(j)}{\varphi(j)}
 \ \ge\ \frac{\varphi(a)}a\big(\log(D/a)-O(1)\big).
```

不带互素条件的和为 $`\log L+O(1)`$，$`L=D/a\ge1`$，由与 $`1/j`$ 作卷积分解得到，局部余因子 $`(1+x/(p-1))(1-x/p)`$ 有绝对可和的对数矩且在一取值一。去掉一个素数至多损失比例 $`1/p`$，同 621 的截断比较。$`a>D`$ 时右端可取负，故能补齐全乘积。写 $`\mathcal P=\{p\le w:p\nmid rv\}`$，则

```math
 G(D)\ge\prod_{p\in\mathcal P}\left(1+\frac1{p-2}\right)
 \left(\log D-\sum_{p\in\mathcal P}\frac{\log p}{p-1}-O(1)\right)
 \ge\frac{(1-o(1))\alpha H}{c\mathfrak S(v)}(\log D-\alpha H).
```

最后用第 1 节筛积的倒数。乘 $`\log l`$ 和 $`\log q\le H+O(1)`$ 再求和，除以 $`N_v`$，令 $`\eta\downarrow0`$，扣费上限为

```math
 \frac{2c}{\alpha}\int_{0.487}^{0.513}\frac{dx}{1-2\alpha-x}
 =\frac{2c}{\alpha}\log\frac{487}{461}.
```

## 3. 余量和方向

因 $`f\le1\le F`$，对微分式分别从四和三积分，得

```math
 ct f(t)\ge c(t-4)+2\log3,\qquad ctF(t)+2\le c(t-1)+2.
```

取 $`0.55< c<0.58`$、$`\log3>1.09`$ 和 $`\log(487/461)\le26/461`$。前者例如用第 64 个调和数减去 $`\log65,\log64`$ 夹住欧拉常数。于是下界扣完第 2 节仍超过 $`16.36`$，上界小于 $`24`$。再扣素端至多 $`4+o(1)`$，得 (1)。

**边界。** 现在连单位行都保证合数端大于素端三倍，但仍容许单位行的素端为零。下一步用同一匹配上的不同素处保留两端的联合量，检验总高度能否约束这种分配。完整参照仍沿用 [587 式 (3)](587-height-turaco.md)。

Lean 核因子拆分、消项、常数余量与两端比较。筛、分布定理应用与渐近均为纸面证明。
