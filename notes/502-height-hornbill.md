# 502 · 在更稀的余类上估计素数方程，允许系数和模数共用素因子

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightHornbill.lean)

[501](501-height-thrush.md) 的距离检验需要中心含有许多大于 $`H^{2/3}`$ 的素因子。[490](490-height-kittiwake.md) 的模数对数只有 $`H^{1/4}`$ 量级。下面改变辅助弧的估计。冻结积分的弧集不变。

取 $`H=\log X,\ h=1+\log H,\ Z=H/h^4`$。从不超过 $`Z`$ 的素数积中删去对数和为 $`O(h)`$、倒数和为 $`o(1)`$ 的一些奇素数，得到偶数 $`W`$。有 $`\log W\sim Z,\ W/\varphi(W)\asymp h`$。允许

```math
 X\exp(-100h^2)\le Y\le X,\qquad U\mid W,\quad c\bmod U .
```

范数取 $`1\le t\le4Y,\ t\equiv c\bmod U`$ 上的均方根。对互素正整数 $`a,b`$，设 $`g=ab\le\exp(100h^2)`$ 平方自由，$`j=\omega(g)\le 21h`$。以 490 的奇异级数定义

```math
 E_{a,b}(t)=\sum_{aP+bL=t}\log P\log L-\frac{t}{g}\mathfrak S_{a,b}(t).
```

和取有序素数。存在一个公共的 $`d`$（可能的实例外导子，无例外时置一），一致有

```math
 \boxed{\frac gY\|E_{a,b}\|_{2,c,U,Y}
 \ll H^{-100}2^j\left(1+\frac{(d,g)}{\sqrt d}\right).} \qquad (1)
```

允许 $`(g,U)>1`$。固定的 $`100`$ 可随需要增大，删除量的隐常数相应改变。对数很大的 $`g`$ 要保留右边的最大公因数，到合计支撑时才估计。这是均方结论。

## 1. 各原始特征的短区间误差一起求和

取 $`D=\lfloor\exp(H/h^3)\rfloor,\ T=D^{10}`$。[Thorner–Zaman 定理 2.6](https://arxiv.org/pdf/2208.11123#page=4) 用参数 $`D`$。在导子至多 $`D`$、高度至多 $`T`$ 的原始特征中，除至多一个单实零 $`\beta`$ 外，非平凡零点 $`\rho`$ 均有 $`1-\Re\rho\ge\delta=c_0/\log(DT)`$，其中 $`c_0>0`$ 足够小。若有例外，记该特征为 $`\chi_*`$、导子为 $`d`$。再用[同文命题 6.3](https://arxiv.org/pdf/2208.11123#page=21)，参数改为 $`T`$，实部至少 $`\sigma\ge0`$ 的总数至多 $`10^{103}T^{198(1-\sigma)}`$。按 $`k\delta\le1-\Re\rho<(k+1)\delta`$ 分层，得

```math
 \sum_{\chi}^{*}\sum_{\rho}' X^{-0.8(1-\Re\rho)}
 \ll\sum_{k\ge1}\exp(198(k+1)\delta\log T-0.8k\delta H)
 \ll\exp(-c_1 h^3).
```

撇号限上述高度且去掉例外，星号遍历导子至多 $`D`$ 的原始特征，含导子一。用 [Siegel 界，定理 12](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf) 得例外若存在必有 $`d>H^B`$ 对每个固定 $`B`$ 最终成立。照 490 第 1 节删掉整除导子且大于 $`h`$ 的素因子，直到 $`d/(d,W)>H^{240}`$。最后一个至多 $`Z`$，删除量满足开头要求。

令 $`L_0=Y/D^3`$。在 $`[0,4Y]`$ 上取测度

```math
 \mu_\chi=\sum_P\chi(P)\log P\,\delta_P
 -[\mathrm{cond}(\chi)=1]\,dx+[\chi=\chi_*]x^{\beta-1}dx .
```

无例外时末项去掉。令 $`e_\chi`$ 为长度至多 $`L_0`$ 的区间上测度值的模的上确界除以 $`L_0`$。则

```math
 \sum_\chi^* e_\chi\ll\exp(-c_2 h^3). \qquad (2)
```

在 $`X^{0.8}`$ 以上，用 [Assing 讲义定理 7、8](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf#page=45) 的截断显式公式，在同一高度 $`T`$ 作端点差。每个剩余零点的贡献为负的 $`\int_u^v x^{\rho-1}dx`$，不单独估计 $`1/\rho`$。特征相关的常数消失。平凡零点项、端点、截断、去素数幂总共每特征只花 $`O(H+YH^2/T+\sqrt Y H^2)`$。小于 $`X^{0.8}`$ 部分直接用 $`O(X^{0.8}H)`$，例外若有满足 $`\beta>3/4`$。误差乘 $`O(D^2)`$ 再除 $`L_0`$ 仍足够，零点部分用上面的分层。

截测度至 $`[0,4Y/a]`$，记其在 $`a\theta`$ 处的 Fourier 变换为 $`B_{\chi,a}(\theta)`$，约定指数取正号。与 $`[-L_0,0]`$ 的指示函数卷积，所得函数模至多 $`L_0e_\chi`$，支撑长 $`O(Y/a)`$。在 $`|\theta|\le D/Y`$ 上窗口的变换模至少 $`L_0/2`$，因为 $`a/D^2=o(1)`$。由 Plancherel 和变量代换得

```math
 \|B_{\chi,a}\|_{L^2(|\theta|\le D/Y)}\ll\sqrt Y\,e_\chi/a. \qquad (3)
```

## 2. 先合并同一对导子出现的所有弧

如 490 第 2 节，以既约 $`u/q,\ q\le D`$ 为中心、半宽 $`D/Y`$ 划辅助弧。外部同样用 [178 第 4 节](178-pair-mask.md) 的估计，均方根至多 $`O(Y\sqrt{UH}D^{-1/5})`$，因 $`\log U=o(\log D)`$ 足够。

在一条弧上将 $`S_a=\sum_{aP\le4Y}\log P\,e(aP(u/q+\theta))`$ 按模 $`q_a=q/(q,a)`$ 的乘法特征展开。每个特征由唯一原始特征诱导。若导子为 $`f\mid q_a`$，其系数模至多 $`\sqrt f/\varphi(q_a)`$，由 490 的 Möbius 展开和本原 Gauss 和得出。每项对应 (3) 加普通积分或负的例外积分，后两者只在对应原始特征出现，范数均 $`O(\sqrt Y/a)`$。去掉非单位素数和把诱导特征换回原始特征，每弧逐点总代价至多 $`O(DH)`$，用总弧长 $`O(D^3/Y)`$ 与平凡和界即可忽略。

考察乘积中含至少一个 (3) 的项。固定原始特征对，导子 $`f_1,f_2`$，写 $`l=[f_1,f_2]`$ 为最小公倍数。取积分绝对值，用 Cauchy 不等式，对每个 $`q`$ 至多 $`q`$ 个分子求和。除去 $`Y/g`$ 和对应的误差因子（每个误差项带 $`e_\chi`$），所付总额至多

```math
 \sum_{\substack{q\le D\\ l\mid q}}
 \frac{q\sqrt{f_1 f_2}}{\varphi(q_a)\varphi(q_b)}
 \ll h^2g \sum_{\substack{q\le D\\ l\mid q}}
 \frac{\sqrt{f_1 f_2}}q
 \ll h^2g(1+\log D).
```

这里 $`(q,a)(q,b)=(q,g)`$，且 $`\sqrt{f_1f_2}\le l`$。用 (2) 可吸收 $`g\le\exp(100h^2)`$。若先在每条弧把全部特征换成同一个误差上界，就失去了这个节省。

## 3. 例外在两端同时出现时

**第 514 轮补正。** 若 $`(g,t)>1`$，则本式的主项为零，指定一个公素因子就强制一端的素数等于它，另一端也唯一，误差在乘 $`g/Y`$ 后仍可略。以下普通项的逐个系数截尾只需用于 $`(g,t)=1`$ 的右侧。其余误差的均方估计仍可覆盖整个余类。见 [514 第 3 节](514-height-cotinga.md)。

普通积分乘普通积分沿 490 第 4 节恢复主项，$`\log(gt)=O(H)`$，乘 $`q^{1/h}`$ 控尾仍给 $`h^{O(1)}D^{-1/h}`$。余下含例外积分的项要求 $`q=dr`$。仅一端例外时系数模至多

```math
 \ll h^2 (q,g)\sqrt d/q^2
 \le h^2 (r,g)(d,g)\sqrt d/q^2 .
```

两端例外时有 $`d\mid q_a,\ d\mid q_b`$，因 $`(a,b)=1`$ 得 $`d(q,g)\mid q`$，所以 $`(q,g)\mid r`$。此时用 $`h^2 (r,g)d/q^2`$ 的常数倍即足。每组积分与分子无关，在 $`t`$ 上一致为 $`O(Y/g)`$。沿模 $`U`$ 的余类，频率最多 $`(q,U)`$ 重合，周期至多 $`D`$，远小于样本长度。故如 490 第 3 节，每模的系数界只需乘 $`\sqrt{2q(q,U)}`$。合计并除去 $`Y/g`$，得到

```math
 \ll h^2\sqrt{\frac{(d,U)}d}
 \left(1+\frac{(d,g)}{\sqrt d}\right)
 \sum_{r\ge1}\frac{(r,g)\sqrt{(r,U)}}{r^{3/2}}.
```

级数 $`\ll 2^j h`$。在 $`p\mid g`$ 处，即使 $`p\mid U`$，因二者平方自由，局部因子至多 $`1+(1-p^{-3/2})^{-1}\le 2(1+1/(p-1))`$。其余 $`p\mid U`$ 处至多 $`1+1/p+O(p^{-5/2})`$，其余素数给有界积。用 $`gU/\gcd(g,U)`$ 上的 Mertens 乘积界和删除规则即得 (1)。

下一步把 $`Y`$ 取为约去两端共因子后的区间尺度，同时把 $`U`$ 改为约去同一因子后的模数。检验 [501](501-height-thrush.md) 的实际距离是否超出预算，仍须处理步长重数和移位。

Lean 核验导子合并、两端整除、局部因子、分层与窗口尺度的有限代数。零点估计的应用、辅助弧与均方结论为纸面证明。
