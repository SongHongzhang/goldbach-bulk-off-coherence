# 001 · 原命题对 6 的倍数意味着什么

2026-12-14 · [题面](../README.md) · [有理数核算](../scripts/order_bound.py)

**纸面推论，前提尚未证明。** 假设 [L-goldbach-bulk-off-coherence](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bulk-off-coherence) 成立。那么对每个充分大的 6 的倍数 $`n`$，满足 $`p+p'=n`$ 且 $`p,p'\in P_n`$ 的有序素数对至少有 $`n/(4\log^2 n)`$ 个。这里无需另加二次幂移频次弧下界。本文只推出这个方向。

## 1. 固定同一个积分域

沿用题面的 $`S_n,Q=Q_n,L=L_n`$。记 $`R(m)`$ 为全圆上 $`S_n^2 e(-mt)`$ 的积分实部，$`M(m)`$ 为同一被积函数在主弧上的积分实部。对函数 $`F`$ 写

```math
AF=\frac1{2L}\sum_{j=1}^L\big(F(n-2^j)+F(n+2^j)\big).
```

全部频率共用 $`P_n`$ 和原来的主弧。正交性给出 $`R(m)=\sum_{p+p'=m,\ p,p'\in P_n}\log p\log p'\ge0`$。展开余弦，记目标积分实部为 $`J`$，得到

```math
J=R(n)-AR-M(n)+AM-E,\qquad |E|\le\tau_n\sum_{p\in P_n}\log^2 p=o(n).
```

最后一步用 Parseval 和切比雪夫界。移位符号参见[讨论 5445 最新勘误](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5445#discussioncomment-20131984)，截断界见[讨论 6938 的补充](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6938#discussioncomment-20030063)。下面估计的是 **主弧差**，保留了分母相关的积分限。

## 2. 把主弧写成非负的除数和

设 $`T(x)=\int_{-x}^x(\sin(\pi u)/(\pi u))^2\,du`$，原点连续延拓。它从 0 单调增至 1，极限由区间指示函数的 Plancherel 公式给出。令 $`c_q`$ 为 Ramanujan 和。对 $`|m-n|\le\sqrt n`$ 一致有

```math
\frac{M(m)}n=\sum_{q\le Q}\frac{\mu^2(q)c_q(m)}{\varphi(q)^2}T(Q/q)+o(1).
```

给出误差细节。充分大时 $`2Q^2<n`$，异分数的间距至少为 $`1/(qq')`$，分母 1 的两段在圆上合并。对 $`t=a/q+\beta`$ 且 $`|\beta|\le Q/(qn)`$，用 [Siegel–Walfisz 定理，见 Granville 第 3 节](https://dms.umontreal.ca/~andrew/CurrentEventsArticle.pdf#page=15) 逐个既约剩余类分部求和，得

```math
S_n(t)=\frac{\mu(q)}{\varphi(q)}\int_0^n e(\beta x)\,dx+O(n/\log^{12} n).
```

具体地，$`x\ge\sqrt n`$ 时可取模数范围 $`(\log x)^3`$、各类误差 $`O(x/\log^{20}x)`$。小于 $`\sqrt n`$ 的部分用平凡界，覆盖原来的立方截断。分部求和及合并余类最多损失 $`O(q(1+n|\beta|))=O(Q)`$，既约类指数和是 $`\mu(q)`$。主弧总长 $`O(Q^2/n)`$，故平方后的总误差为 $`o(n)`$。主项中 $`e(-m\beta)`$ 可换成 $`e(-n\beta)`$，相对相位误差 $`O(Q/\sqrt n)`$，积分绝对误差 $`O(nQ^3/\sqrt n)`$。积分内的线性相位于是正好消去，令 $`u=n\beta`$ 即得上式。

以下 $`m`$ 都为偶数。把奇分母 $`s`$ 和 $`2s`$ 合并，定义 $`U(x)=\mathbf{1}_{x\ge1}T(x)+\mathbf{1}_{x\ge2}T(x/2)`$。对奇平方自由数 $`d`$ 定义

```math
g(d)=\prod_{p\mid d}\frac p{(p-1)^2},\qquad f(d)=\prod_{p\mid d}\frac1{p-2},\qquad
C=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right).
```

空积为 1。由 $`c_p(m)=p\mathbf{1}_{p\mid m}-1`$ 的乘积展开，得到

```math
M(m)/n=\sum_{d\mid m,\ d\le Q} g(d)H_Q(d)+o(1),\qquad
H_Q(d)=\sum_{(b,d)=1}\frac{\mu(b)}{\varphi(b)^2}U(Q/(db)).
```

此处及下文的 $`d,b`$ 均限奇平方自由数。关键是 $`H_Q(d)\ge0`$。首项 $`U(Q/d)`$ 支配其余项的绝对值之和，因为 $`U`$ 单调，且

```math
\sum_{b>1}\frac{1}{\varphi(b)^2}
\le \exp\left(\sum_{k\ge1}\frac1{(2k)^2}\right)-1<1.
```

所以 $`0\le H_Q(d)\le4`$。对固定 $`d`$ 用绝对收敛和欧拉乘积可得 $`g(d)H_Q(d)\to 2C f(d)`$。当 $`6\mid n`$ 时，仅保留 $`d=1,3`$ 就给出 $`M(n)/n\ge 4C-o(1)`$。这里没有对变动的 $`n`$ 一致地把截断级数换成完整奇异级数。

## 3. 移位只遇到与 6 互素的奇除数

若 $`6\mid n`$，则 $`3\nmid n\pm2^j`$。记 $`r_d`$ 为 2 模 $`d`$ 的乘法阶，约定 $`r_1=1`$。对每一个符号，满足 $`d\mid n\pm2^j`$ 的指数至多落入模 $`r_d`$ 的一个剩余类，频率最多为 $`1/r_d+1/L`$。令

```math
D=\sum_{3\nmid d}\frac{f(d)}{r_d}.
```

下一节证明 $`D<5/3`$。固定 $`d\le Y`$ 后用上一节的逐项极限。对 $`Y<d\le Q`$ 用 $`g(d)\le f(d)`$ 及 $`H_Q(d)\le4`$，尾部至多为

```math
4\sum_{d>Y,\ 3\nmid d}\frac{f(d)}{r_d}+\frac4L\sum_{d\le Q} f(d).
```

第二项趋于零，因为 $`\sum_{d\le Q}f(d)=O(1+\log Q)`$。将 $`df(d)=\prod_{p\mid d}(1+2/(p-2))`$ 展开并交换求和，余下的乘积由 $`\prod_{p>2}(1+2/(p(p-2)))`$ 控制。先让 $`n`$ 再让 $`Y`$ 趋向无穷，就有 $`AM/n\le 2CD+o(1)`$。

## 4. 给乘法阶级数一个可复核的上界

按阶求和的思路见 [Erdős 对 Romanoff 级数的讨论](https://www.renyi.hu/~p_erdos/1971-14.pdf#page=2)。这里给出所需权重和常数的独立估计。展开 $`1/r_d`$ 为望远镜和。若 $`r_d\le r`$，则 $`d`$ 的每个素因子整除 $`V_r=\prod_{k=1}^r(2^k-1)`$，故

```math
D\le\sum_{r\ge1}\frac{A_r}{r(r+1)},\qquad
A_r=\prod_{p\mid V_r,\ p\ge5}\frac{p-1}{p-2}.
```

**前 512 项。** 对 $`p<2^{16}`$，按 $`2^r-1`$ 首次被 $`p`$ 整除的时刻计入。更大的素因子有至多 $`h=\lfloor r(r+1)/32\rfloor`$ 个，因为 $`V_r<2^{r(r+1)/2}`$。每个因子至多为 $`1+1/65535`$，故它们的积至多为 $`65535/(65535-h)`$，由二项式展开和几何级数可知。在仓库根目录执行 `python scripts/order_bound.py`，有理数运算得前段上界约为 1.2818836506，严格小于 $`31/24`$。

**无穷尾。** 设 $`A_r`$ 有 $`k`$ 个因子，则 $`k\le r(r+1)/4`$。第 $`i`$ 个素数从小到大至少为 $`3i+1`$，这是因为只需考虑与 6 互素且至少为 5 的整数。由

```math
\left(\frac{x}{x-1}\right)^3\le\frac{x+1}{x-2}\quad(x\ge3)
```

取 $`x=3i`$ 并连乘，得 $`A_r^3\le3k+1\le r^2`$ 对 $`r>512`$ 成立。尾和至多为 $`\int_{512}^{\infty}x^{-4/3}\,dx=3/8`$。合并即得 $`D<5/3`$。

## 5. 合并与缺口

因为 $`C\ge\prod_{k\ge2}(1-k^{-2})=1/2`$，对充分大的 6 的倍数有

```math
M(n)-AM\ge (4-10/3)Cn-o(n)\ge n/3-o(n).
```

若题面的 $`J\ge-n/1152`$ 成立，则由 $`AR\ge0`$ 得 $`R(n)\ge(1/3-1/1152)n-o(n)\ge n/4`$。每对权重至多 $`\log^2 n`$，从而得到开头的条件推论。

**还缺什么。** 主弧差的正下界使目标更难满足。仍须证明真实素数权下 $`R(n)-AR`$ 足够大。下一步尝试改变互补素数对的权重，在保留主弧精度和次弧逐点上界的同时把这项变成非正。

## 核验范围

[LocalOrder.lean](../lean/LocalOrder.lean) 的 BOC.cubicStep 和 BOC.productBound 验证尾部乘积的代数不等式。BOC.necessary 把 $`AR, M(n), AM, E`$ 分别记为 $`A,M,B,\mathrm{err}`$，以主弧两界、$`E\ge-\delta`$、$`\delta\le n/100`$ 和目标下界等为显式假设，推出 $`R(n)\ge n/4`$。首稿只给了误差的上界，Lean 检查暴露了方向问题，现取绝对值界提供的下界。

在 Lean 4.36.0、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 的工程内，将文件放在该工程的 lean 子目录后可用下列命令复查。三条引理只使用标准三公理。主弧公式、乘法阶计数和极限交换仍为纸面推导，有限核算由 Python 完成。未获平台验收。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/LocalOrder.lean
```
