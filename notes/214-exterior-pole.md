# 214 · 用固定二进尺度的外幂读出双合数差

2026-12-16 · [题面](../README.md) · [改权](213-rough-bias.md) · [Lean](../lean/ExteriorPole.lean) · [数值检查](../scripts/test_exterior_pole.py)

[209](209-edge-rate.md) 的限制针对一个矩阵在不同尺度下的指数值。这里固定二进尺度为 1，改变矩阵。用外幂的直和把加权各层放进**对数**局部值。在 [213](213-rough-bias.md) 的双空行上，$`O(\sqrt k)`$ 个这样的量就能保留奇数侧、偶数侧和交叉项的总和。系数绝对值之和一致有界。矩阵维数会增长，不主张计算效率。

## 1. 两端取最小值

取 213 的 $`c=2`$，在每个和数 $`w`$ 上置

```math
 i=\omega(x)-1,\quad j=\omega(w-x)-1,\quad
 b=\min(i,j),\quad a=A_2(x)A_2(w-x).
```

用 $`q=1/16`$。逐行取整数列向量 $`(2^{4i},2^{4j})^t`$，由初等整行变换化成唯一的非零 Smith 项 $`2^{4b}`$。在原行上 $`b>0`$ 恰表示两端都至少含两个不同素因子。因为每个非平方自由行都有一端被某个 $`p>Z`$ 的平方整除，非平方自由行的总权重至多 $`O(H^2 4^v/Z)`$。于是

```math
 [R_2,R_2]_w=\mu_0(a\mathbf1_{b>0})+o(1),\qquad
 \mu_0(|a|)\ll M^2\mathfrak S(w)\ll v^2 h .\qquad (1)
```

最后一步来自 [212](212-rough-parity.md) 的两端平方估计和 Cauchy，改权只作有界倍数变化和 $`O(1/M)`$ 的平移。

分别取 $`a_+=\max(a,0),a_-=\max(-a,0)`$。以下对两种符号都读出

```math
 L_t^\pm(w)=\mu_0\big(a_\pm\log(1+q^b 2^t)\big),\quad t=0,1,\ldots,4m-1 .
```

说明整数实现。取 $`K=\lceil H^6\rceil`$，按 $`\lfloor K a_\pm\rfloor`$ 次复制各列，非零 Smith 项的总数记为 $`N`$。把这一矩阵记为 $`D`$，取

```math
 \bigoplus_{r=0}^N 2^{t(N-r)}\bigwedge^r D .
```

按 [OpenAI 12 月 14 日稿的矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，取两点间距 1。局部值是所有非零对角项的二进绝对值之和的自然对数。由乘积展开，加上 $`tN\log 2`$ 后乘 $`H^2/(Kn)`$ 就得到上述读数，误差 $`O(H^2(1+m)/K)`$。空表按零读数处理。这里仅用普通外幂的有限乘积公式。

## 2. 一个带符号的标量逼近

写

```math
 f_j(s)=\frac{\log(1+2^{2j+1}s)-\log(1+2^{2j}s)}{\log 2},
 \quad j=0,\ldots,2m-1.
```

存在只依赖 $`m`$ 的实系数，$`F_m=\sum_j c_j f_j`$，使得

```math
 \sum_j|c_j|\ll1,\quad F_m(1)=1,\quad F_m(q^i)=0\ (1\le i\le m),
 \qquad 0\le(-1)^m F_m(q^b)\ll q^{m^2/2}\ (b>m).\qquad (2)
```

为证这一点，先将每一列函数换成 $`s/(s+p_j)`$，其中 $`p_j=q^{\alpha_j},\ \alpha_j=j/2+\eta_j,\ 0\le\eta_j\le1/4`$。除在 $`1,q,\ldots,q^m`$ 的条件外，要求原点的 1 至 $`m-1`$ 次系数均为 0。解为

```math
 R(s)=C\,\frac{s^m\prod_{i=1}^m(s-q^i)}
                    {\prod_{j=0}^{2m-1}(s+p_j)},\qquad
 C=\frac{\prod_j(1+p_j)}{\prod_i(1-q^i)}\ll1.
```

齐次条件使次数不超过 $`2m`$ 的分子有至少 $`2m+1`$ 个零点，按重数计。各极点互异，所以解唯一。$`b>m`$ 时符号为 $`(-1)^m`$，且提出 $`q`$ 的幂次至少为

```math
 mb+m(m+1)/2-\sum_j\alpha_j\ge m^2/2 .
```

部分分式中第 $`j`$ 列的系数绝对值为

```math
 C p_j^{m-1}\frac{\prod_i(p_j+q^i)}{\prod_{l\ne j}|p_j-p_l|}
 \ll q^{j\alpha_j-\sum_{l< j}\alpha_l-\sum_i(\alpha_j-i)_+}
 \le q^{j^2/8}.
```

确实，提出各项较大幂值后，分母剩积至少为 $`\prod_{d\ge1}(1-q^{d/4})^2>0`$，分子剩积至多为 $`\prod_{d\ge0}(1+q^d)^2`$。指数前两项之差至少为 $`j^2/4`$，末和至多 $`(\alpha_j-1/2)^2/2\le j^2/8`$（$`j=0`$ 时末和为零）。

现在把每个 $`\eta_j`$ 独立均匀积分。单列平均正是 $`f_j`$。设原线性系统矩阵为 $`B`$，则 $`\det B`$ 在整个参数盒连续且不为零，故同号。按列多线性，积分后的系统行列式是原行列式的平均。由 Cramer 法则，其解就是原解按 $`|\det B|`$ 加权的平均。函数值也有同一结论，方法是把待求值处的各列排在底行，把右端加一个 0 排在末列。新行列式除以 $`-\det B`$ 即原函数值。于是符号与界全部传递，得 (2)。

## 3. 放回有向差

取 $`m=C_0\sqrt k+O(1)`$，$`C_0^2\log(16)>2`$。令

```math
 T_m^\pm(w)=\mu_0(a_\pm)-
   \sum_j c_j\frac{L_{2j+1}^\pm(w)-L_{2j}^\pm(w)}{\log 2}.
```

第一项可以用复制数 $`N`$ 恢复，误差至多 $`H^2/K`$。偶数 $`m`$ 给 $`\mu_0(a_\pm\mathbf1_{b>0})`$ 的下界，奇数给上界。用的是未取整读数，矩阵实现另有上述趋零误差。令 $`T_{\rm lo}`$ 为正部取偶、负部取奇再相减的量，$`T_{\rm hi}`$ 用相反奇偶。由 (1)、(2)，绝对误差一致为

```math
 O\left(v^2 h\, q^{m_{\min}^2/2} + H^2(1+m_{\max})/K + H^2 4^v/Z\right)=o(1).
```

因此得到固定尺度下的充分判据

```math
 \frac{J(n)}n\ \ge
 \Delta(n)+T_{\rm lo}(n)-A_n T_{\rm hi}(w)
     -\mathfrak S(n)+A_n\mathfrak S(w)+o(1).\qquad (3)
```

其中 $`A_n`$ 仍指移位平均。式 (3) 也可以按 (1)–(2) 反向估到相差 $`o(1)`$。它计入了 [213](213-rough-bias.md) 中全部交叉项。下一步需要独立比较这些对数读数的有向组合。单有稳定恢复不能保证组合达到 $`-1/1152`$ 加固定正余量。

## 4. 标量误差的限制

对任意 $`r`$ 个正数 $`p_j`$ 和实系数设 $`F(s)=\sum_j b_j\log(1+s/p_j)`$，要求 $`F(1)=1`$。置 $`\epsilon=\max_{1\le i\le2r}|F(q^i)|`$。中值定理在每段 $`(q^{2i},q^{2i-1})`$ 中给出点 $`x_i`$，使 $`|F'(x_i)|\le2\epsilon/((1-q)q^{2i-1})`$。将次数不超过 $`r-1`$ 的多项式 $`F'(s)\prod(s+p_j)`$ 按这些点插值。对 $`q\le s\le1`$，分母乘积只会增大，且 $`|x_i-x_l|\ge(1-q)q^{2\min(i,l)}`$，故

```math
 |F'(s)|\le 2r\epsilon(1-q)^{-r}q^{-r^2-r+1}.
```

积分得 $`\epsilon\ge\exp(-O(r^2))`$。故若要求每层误差小于 $`1/h`$，读数个数至少为 $`\Omega(\sqrt k)`$。该限制针对固定底数与这一类对数函数，未排除对实际整数加权后另有抵消。

[数值脚本](../scripts/test_exterior_pole.py) 用 460 位十进制精度解平均后的方程。$`1\le m\le11`$，逐层测试 $`0\le b\le25`$，最大低层误差小于 $`10^{-413}`$，尾部符号全部相符，样本中 $`\sum|c_j|<5.47`$。这是数值复核。[ExteriorPole.lean](../lean/ExteriorPole.lean) 依 [009](009-marks.md) 严格通过 8 条有限声明，限标准三公理，覆盖最小值识别、对数差、指数不等式和符号误差合并。外幂应用、插值证明与渐近推导为纸面结果。原命题未证。
