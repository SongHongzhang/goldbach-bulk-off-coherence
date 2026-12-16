# 555 · 相邻整数作标记，零同号交叠也能逼近最优值

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightSawbill.lean)

[554](554-height-garganey.md) 按普通主项配平两张表后，还给正线留了一点优势，以保证最优值使用同一分支。现在把那个优势设为零。用相邻整数代替一和二，保留模二的全部标记，改变实处平方范数的斜率。下文给出两种精度要求，一种允许看到左标记后只配异号，另一种事先就固定为恒等换基。

## 1. 没有预留优势时

在 554 式 (2) 取 $`\delta=0`$。记 $`P_i,Q_i`$ 为正负留边数，$`a_i,b_i`$ 为其中的双素数目，$`d_i=a_i-b_i`$。记 $`N_i=P_i+Q_i`$，$`M_i=P_i-d_i`$ 仍是原来标二的个数。省略下标表示逐块求和。设

```math
 \lambda=\frac{H^2}{c_* n},\qquad
 z_i=M_i-N_i/2=(P_i-Q_i)/2-d_i .
```

对每个充分大的中心有

```math
 \begin{aligned}
 \lambda\sum_i |P_i-Q_i|&=o(1),\qquad
 \lambda\sum_i(|d_i|+|z_i|)\ll h,\\ \lambda N&\asymp\frac{H}{B_0}\big(\mathfrak S(n)+1\big),\\ J(n)/n&=\mathfrak S(n)-a_0(n)+\lambda\sum_i d_i+o(1).
 \end{aligned}\qquad (1)
```

第一式把 554 第 2 节的单端误差求和，得 $`O(h^2/B_0)`$，这里 $`B_0\asymp H^{1/3}/h^2`$。双素数目用该节单类上界，$`K_v J_0\ll Xh`$。总留边数由两表在每块都有主项 $`c_*w_j A v F(v)/(H B_0)`$ 得到，移位奇异级数的平均上下有绝对正常数界，见 [004](004-truncation.md)。最后一式直接用 554 式 (3)，其证明与最优分支无关。

## 2. 一个能省一单位的二阶块

取 $`t=5^k,\ a=t^2,\ b=a+1`$，$`k`$ 为正整数。把原标记一换成 $`a`$，二换成 $`b`$。在距离一的两位置上按 [同时比较的矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L269)，二进尺度一的指数读数仍为 $`N-M/2`$，因为 $`a`$ 奇且 $`b\equiv2\bmod4`$。其他素处的读数可以改变。

写 $`x+iy=(3+4i)^k(t+i)`$。则

```math
 x^2+y^2=ab,\qquad (x,y)=1.
```

事实上 $`3+4i=(2+i)^2`$，其幂不被有理素数五整除，因为不含共轭素因子。$`t+i`$ 本身原始，且两因子范数互素。故乘积没有有理素数因子。$`x,y`$ 皆奇。于是由 Smith 标准形

```math
 \begin{pmatrix}a&0\\0&b\end{pmatrix}\quad\longrightarrow\quad \begin{pmatrix}x&-y\\y&x\end{pmatrix}
```

可由两端整可逆换基实现，两边不变因子均为 $`1,ab`$。平方范数减少 $`a^2+b^2-2ab=1`$，这对的行列式下界取等。

只配来自相反符号且标记不同的两项。每个二阶块模二的像和其点积正交补均为同一条直线，但两来源异号。由 [543 第 4 节](543-height-guillemot.md) 的定义，直线分别来自不同符号的奇、偶空间，故同号交维数全为零。转置同理，单点也不贡献。第 $`i`$ 块可作的对数为

```math
 R_i=\min(P_i-a_i,Q_i-b_i)+\min(a_i,b_i),\qquad
 N_i/2-R_i=(|P_i-Q_i-d_i|+|d_i|)/2.
```

## 3. 夹住所有整换基

令 $`\mathcal Q`$ 为换基后的总平方范数，$`L_i=N_iab+(2a+1)z_i`$。在每个非空匹配支撑上，对全部奇异值的平方取算术几何平均。由行列式的绝对值 $`a^{N_i-M_i}b^{M_i}`$，

```math
 \mathcal Q_i\ge N_i ab\exp\left(\frac{2z_i}{N_i}\log(b/a)\right)
 \ge L_i-|z_i|.
```

末步用 $`2a\le 2ab\log(b/a)\le2b`$。恒等换基的值恰为 $`L_i+N_i/2`$。用第 2 节的异号构造就得到

```math
 \sum_i (L_i-|z_i|)\le\min\mathcal Q
 \le\min_{\text{零同号交叠}}\mathcal Q
 \le\mathcal Q_{\rm pair}=\sum_i(L_i+N_i/2-R_i).
```

故三者与 $`\sum_i L_i`$ 的距离均为 $`O(h/\lambda)`$。令 $`k`$ 随尺度增长使 $`a/h\to\infty`$，由 (1) 对上述三个值中的任一个 $`Q`$ 都有

```math
 \boxed{\frac{J(n)}n=\mathfrak S(n)-a_0(n)
 +\frac{\lambda}{2a+1}\left(
 Nab+(2a+1)(P-N/2)-Q\right)+o(1).}
 \qquad (2)
```

特别地，若 $`k`$ 取使 $`25^k\ge h^2`$ 的最小正整数，零交叠已足以达到读数精度。此构造需要看左标记。

## 4. 恒等换基的门槛

在同样的 $`a/h\to\infty`$ 下，恒等换基与最小值之差乘 $`\lambda/(2a+1)`$ 恰为

```math
 \frac{\lambda N}{2(2a+1)}+O(h/a).
```

故它能在每个中心统一达到趋零误差，当且仅当 $`a/(Hh/B_0)\to\infty`$。充分性用 (1)，必要性取 $`n`$ 为 $`W`$ 的倍数，故 $`\mathfrak S(n)\asymp h`$。这里同一尺度共用 $`a`$。这只给恒等换基的门槛，未排除更好的预选基。

**边界。** (2) 中尚须给 $`Q`$ 独立的上界。若直接用恒等换基并将已知的 $`N/2`$ 加回参照，会精确读到 $`\sum_i d_i`$，其方向仍未知。[540](540-height-crane.md) 和 543 对一二标记的障碍继续成立。下一步在原来的一二标记及新的相邻标记上都不读取左端，问同一个预选整换基能否同时控制两种可能的标记。

Lean 核验旋转行列式、范数乘法、二阶节省、配对、插值和有向恢复。高斯整数、Smith 形、奇异值与原题归约为纸面推导。
