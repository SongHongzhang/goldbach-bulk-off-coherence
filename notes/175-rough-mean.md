# 175 · 截尾趋零时仍会多算一阶量

2026-12-15 · [题面](../README.md) · [上篇](174-rough-pair.md) · [Lean](../lean/RoughMean.lean)

[174](174-rough-pair.md) 用中心截尾支付粗数配对的增量。这个增量能否再由移位平均抵消？这里给出一族真实整数，说明移位平均可以远小于中心增量。没有改变题面的素数权。

## 1. 两个常数

沿用 174 的 $`E_v`$、$`A`$、$`\Delta`$。为强调中心依赖，记 $`U(n)=E_n-AE_v`$。取固定 $`\lambda>0`$ 和实数 $`a`$，令

```math
 H=\log n,\quad h=\log H,\quad k=\log h,\quad t=\log k,\qquad
 \delta(n)=\frac{\lambda k}{h(t-a)} .
```

对充分大的偶数，这在 174 的范围内。纸面结论为

```math
 16e^\gamma\lambda\ \le
 \limsup_{2\mid n,\ n\to\infty}(U(n)-\Delta(n))
 \ \le\ 64e^\gamma\lambda .
 \qquad (1)
```

下界可以只在 $`|\Delta(n)|\le1/k`$ 的中心取得。更精确地，任取固定 $`c>1`$，每个充分大的 $`[X,2X]`$ 内有这样的偶数满足

```math
 U(n)\ge16e^\gamma\lambda\frac{t-c}{t-a}-o(1/t).
 \qquad (2)
```

上界由 174 第 5 节同样的分情况得到。取任意固定 $`c'<1`$，大截尾区 $`U-\Delta\to-\infty`$，其余区域 $`U-\Delta\le64e^\gamma\lambda(t-c')/(t-a)+o(1/t)`$。以下证明下界。

## 2. 选模数时排除一个可能的偏差

本节起 $`H,h,k,t`$ 改用 $`X`$ 定义。置

```math
 g=2h(t-c)/k,\quad y=e^g,\quad D_0=\prod_{p\le y}p.
```

有 $`\log D_0\sim y=H^{o(1)}`$，且 $`y/h^A\to\infty`$ 对任意固定 $`A`$ 成立。我们能选 $`D=D_0`$ 或 $`D_0/p_*`$，其中 $`p_*>h`$，使每个模 $`D`$ 单位类 $`u`$ 上一致有

```math
 \sum_{\substack{p\le x\\p\equiv u\bmod D}}\log p
 =\frac{x}{\varphi(D)}(1+O(H^{-20})),
 \qquad X^{1/3}\le x\le 2X.
 \qquad (3)
```

对 $`D_0`$ 用 [Tao 的定量 Linnik 定理 2](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/)，参数范围同 [041 第 3 节](041-progression-mean.md)。由于 $`\log x/\log D_0\gg H^{1-o(1)}`$，定理的两个误差和去素数幂的误差都可取到相对 $`O(H^{-30})`$。若没有例外项即成。否则例外项的相对值是 $`-\chi(u)x^{\beta-1}/\beta`$。设导子为 $`d`$。

若 $`d`$ 的所有素因子都不超过 $`h`$，因 $`D_0`$ 平方自由，$`d\le\exp(O(h))=H^{O(1)}`$。当 $`x`$ 在上述范围内时，对各单位类乘 $`\chi(u)`$ 求和。由 Siegel–Walfisz，所得和为 $`O(xH^{-25})`$，故例外项也满足所需精度。若有 $`p_*>h`$ 整除 $`d`$，取 $`D=D_0/p_*`$。每个模 $`D`$ 单位类在模 $`D_0`$ 的单位提升上，$`\chi`$ 的和为零，因为在 $`p_*`$ 处是非主特征。将这些类相加，另补可能漏掉的素数 $`p_*`$ 本身即可。这样保住偶模数，且由 Mertens 公式

```math
 W_D=D/\varphi(D)=e^\gamma g+O(1+g/h)=e^\gamma g+O(1).
 \qquad (4)
```

## 3. 逐个单位类计算一端和两端

取 $`b=\log((1+2\delta(X))/(1-2\delta(X)))`$。先固定 $`z=X^{1/2-\delta(X)}`$，以 $`P`$ 表示 $`[X/H^5,2X]`$ 内的素数指示函数乘 $`H`$，$`T`$ 表示同区间内两个因子都至少为 $`z`$ 的半素数指示函数乘 $`H`$。对每个模 $`D`$ 单位类 $`u`$ 和 $`0\le s\le 2X`$，一致有

```math
 \sum_{\substack{x\le s\\x\equiv u\bmod D}}f(x)
 =\frac{\alpha_f s+O(Xh/H)}{\varphi(D)},\qquad
 \alpha_P=1,\quad\alpha_T=b .
 \qquad (5)
```

第一式直接对 (3) 分部求和。第二式先设 $`X/H^5\le s\le 2X`$。固定较小素因子 $`z\le p\le\sqrt s`$，另一素数在 $`[p,s/p]`$ 内，余类为 $`u/p`$。所有这些端点至少为 $`X^{1/3}`$。在上端用 (3) 及分部求和时，可以从 $`X^{1/3}`$ 开始，更短的前缀用平凡界，其代价在每个 $`p`$ 上远小于 $`s/(p\varphi(D)H^2)`$。减去下端的总误差在乘 $`H`$ 后至多

```math
 \ll \frac1{\varphi(D)}\sum_{p\le\sqrt s}p
 \ll \frac{X}{H\varphi(D)} .
```

下端若取等号，按同一上界处理。上端主项乘 $`H`$ 后为

```math
 \frac{s}{\varphi(D)}\sum_{z\le p\le\sqrt s}\frac{H}{p\log(s/p)}
 =\frac{s}{\varphi(D)}\big(b+O(h/H)\big).
```

最后一步按 174 第 3 节分部求和，使用 $`\log s=H+O(h)`$。扣掉 $`X/H^5`$ 以下的计数仍满足 (5)，更小的 $`s`$ 直接用零。这里及下文将下截点改为 $`X/(2H^5)`$ 或 $`3X/H^5`$，以及将 $`z`$ 乘以任意固定正常数，估计都相同。

设 $`\mathcal N=\{n\in[X,2X]:D\mid n\}`$。对于 $`f,j\in\{P,T\}`$，把第一端按 $`u`$ 分组，另一端须在 $`-u`$。两端全在单位类内。由 (5)，

```math
 \sum_{n\in\mathcal N}(f*j)(n)
 =\frac{3X^2}{2\varphi(D)}
   \left(\alpha_f\alpha_j+O(h/H)\right).
 \qquad (6)
```

具体地，第一端在 $`x`$ 时，另一端的区间长度为 $`\min(X,2X-x)`$，最多两个端点的单项误差由 (5) 的误差吸收。再对这段单调函数分部求和，积分为 $`3X^2/2`$，总变差为 $`X`$。最后加总 $`\varphi(D)`$ 个类。

恢复每个 $`n`$ 自身的截点。其 $`n/(\log n)^5`$ 在上述放宽和收紧的两端之间，且 $`\log(n^{1/2-\delta(n)})-\log z=O(1)`$，后者由对 $`\log n`$ 求导得出。因为各项非负，用两套固定截点夹住，对数权的相对改变为 $`O(1/H)`$。两端和为 $`n`$ 时自动小于 $`n`$。原对数素数配对与内区等权素数配对相差 $`O(h^2/H)`$，见 174。

现在以 $`n/\sum_{m\in\mathcal N}m`$ 为概率，记平均为 $`\mathbb E`$。因分母为 $`3X^2/(2D)+O(X)`$，由 (6) 的两个混合项和一个双半素数项，

```math
 \mathbb E E_n=W_D(2b+b^2)+O(h^2/H).
```

移位均值 $`AE_v\ll\delta(X)+h^2/H`$ 且 $`AE_v\ge-O(H^{-3})`$。由 (4) 及 $`b=4\delta(X)+O(\delta(X)^3)`$，

```math
 \mathbb E U(n)=16e^\gamma\lambda\frac{t-c}{t-a}+o(1/t).
 \qquad (7)
```

## 4. 控制同一批整数的截尾

由 [004 第 2 节](004-truncation.md) 和 [163 第 1 节](163-ap-gain.md)，令 $`w(d)=\mu^2(d)/\varphi(d)`$，可得

```math
 |\Delta(n)|\ll H^{-6}+\sum_{d\mid n}w(d)\min(1,\sqrt{d/Q_X}).
```

先将只含 $`p\le y`$ 的部分放宽到全部 $`d\mid D_0`$。沿用 [043 式 (7) 至 (9)](043-moving-prime.md) 的指数矩，取 $`s=t/g`$。这里 $`\log Q_X=2h+O(1)`$，所以 $`s\log Q_X=k+(c+o(1))k/t`$，相应上界为

```math
 \exp\big(-(c-1+o(1))k/t\big).
```

含有更大素因子的除数总权至多

```math
 \frac n{\varphi(n)}\sum_{\substack{p\mid n\\p>y}}\frac1p .
```

这是在每个被标记素数处提取权重比例 $`1/p`$。因 $`p\nmid D`$，在 $`\mathcal N`$ 上整除的加权概率为 $`O(1/p+D/X)`$。故这项的平均为 $`O(h/y+h^2D/X)`$。合起来 $`\mathbb E|\Delta(n)|=o(k^{-A})`$ 对每个固定 $`A`$ 成立。

由 174 有 $`U(n)\ll k`$。在 (7) 中减去 $`k^3\mathbb E|\Delta(n)|`$，右端仍只改动 $`o(1/t)`$。选一个 $`U(n)-k^3|\Delta(n)|`$ 不低于平均的中心。任何 $`|\Delta(n)|>1/k`$ 的中心都至多给出 $`O(k)-k^2`$。换回该中心的 $`t`$ 即得 (2)。

所以，在不另估粗数比较列的超额部分时，不能把 174 的一阶代价统一压成趋零量。这一结论针对比较步骤。它没有给出原题的坏点，也没有否定将新增量与比较列主项一起估计的可能。下一步试用两个不同权的混合卷积直接消去一阶项。

## 5. 核验范围

[RoughMean.lean](../lean/RoughMean.lean) 在 Lean 4.36.0 及 [009](009-marks.md) 的 Mathlib 上严格通过。`BOC.RoughMean.erase` 核验零和偏差的消去，`triangle` 核验截长公式，`extra` 分离额外除数权，`expand`、`scale` 核验平均主项的代数，`extract` 从受惩罚的平均抽出同时满足两个条件的点。仅使用标准三公理范围内的公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/RoughMean.lean
```

素数分布、指数矩和平均渐近式为纸面证明。原命题未证。
