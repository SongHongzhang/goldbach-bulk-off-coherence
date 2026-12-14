# 097 · 用同一组特征和检验中心和所有移位

2026-12-14 · [题面](../README.md) · [恢复公式](096-step-recovery.md) · [Lean](../lean/JacobiPrune.lean)

在 [096](096-step-recovery.md) 的纸面输入下，中心和所有移位可以共用一个光滑窗口，连窗口的宽度也不必随素数模数改变。对每个模数，删去哪几行、哪几列和哪些乘积特征，都可以在看到系数以后决定。

## 1. 两个中心分开

令 $`n\le m\le2n`$ 为指定偶数，$`V_m=\{m\}\cup\{m\pm2^j:1\le j\le L_m\}`$。沿用 096 的 $`H=\log n`$、$`D`$、$`K_{q,v}`$ 及

```math
 Q=n^{9/20},\qquad T=n^{1/20},\qquad Y=QT=\sqrt n.
```

令 $`W(x)=(x\psi(x))'`$，其中实光滑函数 $`\psi`$ 在 $`[-2,2]`$ 上等于 1，在 $`[-3,3]`$ 外为零。故 $`\int W=0`$，且 $`W((v-m)/Y)=1`$ 对全部 $`v\in V_m`$ 成立。对 $`Q< q\le2Q`$ 的素数和 $`a\in\mathbb F_q^\times`$ 定义

```math
 B_q[m;a]=\frac1n\sum_{\substack{1\le x,y\le3n\\q\nmid xy}}
 \Lambda(x)\Lambda(y)W\left(\frac{x+y-m}Y\right)K_{q,a}(x,y).
```

取平均时删去整除任一 $`v\in V_m`$ 的模数。纸面结论为

```math
 \mathbb E_q\max_{v\in V_m}|B_q[m;v]-D(v)|^2
 \ll n^{-1/40+o(1)} .\qquad (1)
```

对每个 $`v`$，在 $`x+y=v+tq`$ 上实际权为 $`U_\lambda(t/T)`$，其中

```math
 U_\lambda(s)=W(\lambda s+(v-m)/Y),\qquad \lambda=q/Q\in[1,2].
```

这些函数和 $`\partial_\lambda U_\lambda`$ 都有零积分、统一紧支撑及一致的每阶导数界。暂把 $`\lambda`$ 当成独立参数。在 096 第 3 节中，把 $`W`$ 换成上述两种权，证明不变。具体地，$`|t|\le5T`$，小分母用同样的 Poisson 尾界，中段等差数列上的和仍由总变差控制，$`d>T^2`$ 仍用逐项约数界。对所得到的奇异级数和 $`A_q(\lambda)`$ 用

```math
 \sup_{1\le\lambda\le2}|A_q(\lambda)|^2
 \le2|A_q(1)|^2+2\int_1^2|A'_q(r)|^2\,dr .
```

取平均后可代回 $`\lambda=q/Q`$。非中心误差仍用 096 式 (5) 的互异性。常数修正用固定的 $`Y`$，其余修正只需支撑长度 $`O(Y)`$，096 第 4 节的界均保持。最后对 $`O(H)`$ 个点求和即得 (1)。

## 2. 每条特征的一阶矩

写 $`e(t)=\exp(2\pi\mathrm i t)`$，采用负号的 Fourier 变换。对模 $`q`$ 的任一非主特征定义

```math
 F_\chi(t)=\sum_{1\le x\le3n}\Lambda(x)\chi(x)e(xt/Y).
```

则一致有

```math
 \int_{\mathbb R}(1+|t|)|\widehat W(t)|\,|F_\chi(t)|^2dt
 \ll n H^4 .\qquad (2)
```

该特征本原。把 [095 式 (3)](095-half-arc.md) 的积分估计延用至 $`V\le 2n^{0.51}`$。这里只延用逐特征估计。Mellin 高度仍可取 $`n^4`$ 附近，左线所需的不等式为 $`n^{1/5}(\sqrt V+H)^2\ll n`$，零点和的绝对行和仍为 $`O(H^2)`$。换元 $`u=nt/Y`$ 后，$`1\le A\le 2n^{0.01}`$ 时

```math
 \int_{-A}^A |F_\chi(t)|^2dt\ll A n H^4 .
```

在 $`|t|\le n^{0.01}`$ 内按倍增区间相加。在外部用 $`|F_\chi|\ll nH`$ 及 $`|\widehat W(t)|\ll_W |t|^{-300}`$ 即可。

## 3. 任意删项的代价

令 $`N=q-1`$。由 096 第 4 节和 Fourier 反演，

```math
 \begin{aligned}
 B_q[m;a]&=\sum_{\chi,\psi,\chi\psi\ne1} C_{\chi,\psi}(a) I_{\chi,\psi}(m),\\[3pt]
 C_{\chi,\psi}(a)&=\frac{\overline{\chi\psi}(a)}{N^2}
  \sum_{b\bmod q}\overline{\chi(b)}\,\overline{\psi(1-b)},\\[3pt]
 I_{\chi,\psi}(m)&=\frac1n\int_{\mathbb R}\widehat W(t)e(-mt/Y)
     F_\chi(t) F_\psi(t)\,dt .
 \end{aligned}
 \qquad (3)
```

求和条件表示三条特征都非主。先删至多 $`r`$ 行和 $`r`$ 列，再从剩余项中删去至多 $`s`$ 种乘积 $`\chi\psi`$。记余和为 $`B'_q[m;a]`$。对每个允许的 $`q,a`$，有

```math
 |B'_q[m;a]-B_q[m;a]|
 \ll H^4\left(\sqrt{r/q}+s/\sqrt q\right).\qquad (4)
```

先看系数矩阵。对含主特征的完整矩阵，两个特征向量的双线性和等于将它们分别作未归一化的特征变换后，在单位 $`x,a-x`$ 之间配对，再除以 $`N^2`$。反射在定义域上单射，故 Cauchy 和两次 Parseval 给出矩阵范数至多 $`1/N`$。投影到任意行列不会增大范数。去掉非主行列中的 $`\chi\psi=1`$ 时，减去一个范数至多 $`1/N^2`$ 的加权置换矩阵。这里 Jacobi 和的模为 1，因为 $`b/(1-b)`$ 恰遍历除 $`-1`$ 外的单位，零项已去掉。

先计被删行，再计保留行中的被删列。每一块在 (3) 积分内的双线性和至多为 $`2/N`$ 乘两个限制向量的欧氏范数之积。对 $`|\widehat W|\,dt`$ 用 Cauchy 和 (2)，除以 $`n`$ 后至多为 $`O(H^4\sqrt{r/q})`$。固定一个非主乘积，矩阵每行和每列至多一项，非零项模长 $`\sqrt q/N^2`$。确实，把两条共轭特征的 Gauss 和之积按加数之和分组，零和项由乘积非主消失，其余给出 Jacobi 和乘以乘积特征的 Gauss 和。每个非主 Gauss 和模长为 $`\sqrt q`$，这由对模平方按两个单位之比分组得到。再用一次 (2)，每个乘积代价 $`O(H^4/\sqrt q)`$，证明了 (4)。

若只移动 (3) 中的实中心 $`m`$，固定同余类 $`a`$ 及删项集合，则 (2) 的一阶矩还给出

```math
 |B'_q[m+b;a]-B'_q[m;a]|
 \ll H^4(1+s/\sqrt q)|b|/Y .
```

这里用 $`|e(-bt/Y)-1|\le 2\pi |bt|/Y`$。对最大的题面移位，(1) 的常值区间避免了这一估计的损失。

## 4. 对指定偶数的限制

令 $`r\le q/H^{10}`$、$`s\le\sqrt q/H^6`$。由 (1)、(4) 和 [096 式 (2)](096-step-recovery.md)，若指定的 $`m`$ 违反题面下界，则对几乎所有允许的 $`q`$，同时对所有这些删法都有

```math
 \Re\mathcal D_m\big(v\mapsto B'_q[m;v]\big)<-1/2304 .
```

实部是必要的，因为删项可破坏共轭对称。若各点采用同一删法，(3) 中随 $`v`$ 改变的只有 $`\overline{\chi\psi}(v)`$。这把问题集中到乘积特征的相位上。仍缺排除这些偏差同时出现的论证。

## 5. 核验范围

[JacobiPrune.lean](../lean/JacobiPrune.lean) 按 [009](009-marks.md) 的 Lean 和 Mathlib 版本严格核验，仅标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.JacobiPrune.reflect | 部分单射配对的平方界，适用于反射与加权置换去掉权后的配对 |
| BOC.JacobiPrune.aggregate | 非负离散权下，复数和的平方受两端加权平方和之积控制 |
| BOC.JacobiPrune.split | 删行列的精确分拆，重叠部分只计一次 |
| BOC.JacobiPrune.sliceBound | 合并有限组统一模长界 |

积分版 Cauchy、特征展开和 (1)–(4) 为纸面推导。沿用 096 的外部均方输入，未在本地重建该论文的 Lean 证明。
