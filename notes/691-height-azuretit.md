# 691 · 整段共用稀疏带号表，独立抽取的最大误差有精确首项

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightAzureTit.lean)

沿用 [667](667-height-koklass.md) 的保和舍入和 [671](671-height-wrybill.md) 的区间。记 $`H=\log X,h=1+\log H`$，$`V\asymp h^2/H^{1/3}`$ 为 [575](575-height-auklet.md) 的小筛密度。在 $`X\le n< 2X`$ 的全部偶数上共用一次抽取。设 $`H^3\le T\le H^C`$，其中 $`C`$ 固定。对 $`1\le x< 2X`$，两栏 $`i=P,R`$ 各独立抽一个伯努利量

```math
 p_{ix}=\frac{T|g_i(x)|}{XL},\quad \xi_{ix}\sim{\rm Bernoulli}(p_{ix}),\qquad
 a_{ix}=-{\rm sgn}(g_i(x)).
```

概率只需左端。记 $`b_{Px}=U(n-x), b_{Rx}=R(n-x)`$，非正右端取零。抽中的行只存位置、栏和符号。置

```math
 D_n=\sum_{ix}a_{ix}b_{ix}\xi_{ix},\qquad
 W_n=\frac{H_0^2 X}{nT}D_n-8\lambda du .
```

**纸面结论。** 一致有 $`\mathbb E W_n=-J(n)/n-1/2304+o(1)`$。以趋一概率，行数为 $`O(TV)`$，且对任一符号同时有

```math
 \boxed{\max_n\ \pm(W_n-\mathbb E W_n)
 =(\sqrt{2e^\gamma}+o(1))H^2\sqrt{hV/T}.} \qquad (1)
```

这里 $`\gamma`$ 是欧拉常数。故 $`T=H^3`$ 虽逐点方差趋零，全段误差却无界。全段误差依概率趋零当且仅当 $`T/(H^4hV)\to\infty`$。可取 $`T=\lceil H^4\rceil`$。与 [572](572-height-hookbill.md) 的逐线留边不同，同一左行的所有右端共用一枚签。特选实现若要逐项确认误差，仍涉及真实右端。

## 1. 两栏各占一半的最坏方差

期望由 $`a_{ix}p_{ix}=-Tg_i(x)/(XL)`$ 和 671 第 1 节得到。由 [678](678-height-apapane.md) 的总质量，两栏行数期望分别为 $`O(TV),O(T/H)`$，独立性及方差不超过均值给出行数界。令 $`S=\mathfrak S(n), M=ThV/H`$。有

```math
 \sum_x p_{ix}b_{ix}=\frac{nT V}{XH}\left(\frac S2+o(h)\right)
 \quad (i=P,R),\qquad
 v_n={\rm Var}(D_n)=\frac{nT V}{XH}(S+o(h)).
```

事实上 $`||B-F|-B|\le F`$。素数栏用 671 的 $`\sum BU=(1/2+o(1))nSV`$ 与 678 的 $`\sum FU\ll nV`$。粗数栏用 [639 式 (3)](639-height-sabrewing.md)，$`\sum BR=(1/2+o(1))nSHV^2`$，因为 $`D_Y\sim H/2`$ 且 $`HV\to\infty`$。移位后补齐正整数卷积作上界，用 [004](004-truncation.md) 的移位奇异级数平均得 $`\sum FR\ll nHV^2`$。两栏舍入共花 $`O(T/L)`$，最大单行概率至多 $`T/X`$。

由 004 的欧拉积，$`S\le(e^\gamma+o(1))h`$。对 $`p\le H`$ 全取局部增益时，乘孪生常数后每个奇素处恰为 $`(1-1/p)^{-1}`$，二处因子为二，尾部由 $`\sum_{p\mid n,p>H}1/p=O(1/\log H)`$ 和 Mertens 乘积处理。取

```math
 \mathcal N=\{n\in[X,X+X/h]:\prod_{p\le H/h}p\mid n\}.
```

同理其上 $`S=(e^\gamma+o(1))h`$，$`v_n\sim e^\gamma M`$，且 $`|\mathcal N|=\exp(H-o(H))`$。特别 $`H=o(M)`$。对 $`\pm(D_n-\mathbb E D_n)`$ 用 Bernstein 上界 $`\exp(-q^2/(2v_n+2q/3))`$，取 $`q=(n/X)(1+\epsilon)\sqrt{2e^\gamma MH}`$，全段取并得到 (1) 上界。这里及下文 $`0< \epsilon< 1`$ 固定。

## 2. 共享行与大偏差

不同 $`n,m\in\mathcal N`$ 共享的活跃行总概率为 $`o(M)`$。素数栏只筛 $`n-x,m-x`$ 两素，按 [568 第 3 节](568-height-barbthroat.md) 略去整除 $`2(n-m)`$ 的素数，得 $`O(Th^2/H^2)`$。粗数栏由 $`B\le H_0 R`$，只需对每个移位 $`s`$（含零）筛 $`x+s,n-x,m-x`$ 三者皆粗。三根仅在整除 $`(n+s)(m+s)(n-m)\ne0`$ 的素数上重合，计数 $`O(XV^3 h^3)`$。具体地略去这些素数与二、三，按 575 的偶层容斥截到足够大的常数乘 $`h`$，局部密度和 $`O(h)`$，乘积误差至多 $`H^{-20}`$，取整总费 $`X^{o(1)}`$。被略素数的逆密度用上节分界得 $`O(h^3)`$。故粗数栏花 $`O(TV^2 h^3/H+T/L)=o(M)`$。

固定一个方向，记 $`Z_n=\pm(D_n-\mathbb E D_n)`$。令 $`q=(1-\epsilon)\sqrt{2e^\gamma MH}`$，$`a=(1-\epsilon)^2`$。则一致地

```math
 \Pr(Z_n\ge q)\ge e^{-aH+o(H)},\qquad
 \Pr(Z_n,Z_m\ge q)\le e^{-2aH+o(H)}\quad(n\ne m).
```

对 $`t=O(\sqrt{H/M})`$，独立乘积的对数矩母函数为 $`v_n t^2/2+O(M|t|^3)`$，一、二阶导数余项分别为 $`O(Mt^2),O(M|t|)`$，因每行三阶导数受常数倍行概率控制。对二者之和同理，协方差为 $`o(M)`$。取 $`t=q/(e^\gamma M)`$ 即得联合 Chernoff 界。单点下界按 $`e^{tZ_n}`$ 倾斜，选导数等于 $`q+4\sqrt{v_n}`$ 的 $`t\sim q/v_n`$，由上述展开与连续性存在。新方差至多 $`2v_n`$，所以 $`[q,q+8\sqrt{v_n}]`$ 有常数质量，换回得所述下界。超标数的二阶矩与期望平方之比至多 $`\exp(o(H))`$，由 Cauchy 得最大值超标概率至少 $`\exp(-o(H))`$。

## 3. 将概率提高到趋一

写 $`Z_n=A_n-B_n'-c_n`$ 为正命中数减负命中数再中心化。令 $`K=\lceil C_1 M\rceil`$，常数充分大，令 $`Z=\max_{\mathcal N}(\min(A_n,K)-B_n'-c_n)`$。截断改变结果的概率至多 $`\exp(-\Omega(M))`$。重抽单行 $`i`$ 得 $`Z^{(i)}`$，给定原表只对新签取期望，则

```math
 \sum_i\mathbb E'[(Z-Z^{(i)})_+^2]\le K+\max_n\mathbb E B_n'\ll M .
```

只看原表取到最大值的一个中心。正项下降须原已命中且正计数不超过 $`K`$，负项则须新命中。

给出所需浓缩的推导。对 $`Y=e^{tZ}, t>0`$，熵 $`{\rm Ent}(Y)=\mathbb E(Y\log Y)-\mathbb EY\log\mathbb EY`$ 至多为各单行条件熵的期望之和。两组的情形由先条件分解再用熵的凸性，归纳即可，凸性由 $`u\log(u/v)`$ 的联合凸性得到。单行熵由 Jensen 不超过条件协方差 $`{\rm Cov}_i(Y,\log Y)`$。用独立副本展开，按较大者定向，利用 $`1-e^{-r}\le r`$，得到

```math
 {\rm Ent}(Y)\le t^2\mathbb E\left[Y\sum_i\mathbb E'[(Z-Z^{(i)})_+^2]\right]\le C_2Mt^2\mathbb EY .
```

因此 $`\psi=\log\mathbb EY`$ 满足 $`(\psi/t)'\le C_2M`$。积分得 $`\psi\le t\mathbb EZ+C_2Mt^2`$，二阶展开给方差 $`O(M)`$，上尾离均值 $`r`$ 的概率至多 $`\exp(-r^2/(4C_2 M))`$。第 2 节迫使 $`\mathbb EZ\ge q-o(\sqrt{MH})`$，再由方差界得趋一概率下界。对两个方向分别做，令 $`\epsilon`$ 任意小即证 (1)。

## 4. 同一个两点整数张量

每个抽中行取 $`a=a_{ix}`$，三态右端 $`j=R+U`$ 按栏给出 $`b=[j=2]`$ 或 $`[j\ge1]`$。取距离一的两点，矩阵为以下整乘积的直和

```math
 \begin{pmatrix}5^2&5^{2-a}\\0&5^6\end{pmatrix}
 \begin{pmatrix}5^{2b}&0\\0&5^{2(1-b)}\end{pmatrix}.
```

最低 Smith 指数为 $`2-ab`$，总指数十，故 $`D_n`$ 为两倍行数减全阵前半指数和。这里只在构造矩阵时作普通矩阵积。下一步检验不依赖实际配对的两因子信息能否给 $`W_n\le1/4608`$。误差足够小仍不意味着读数满足这个上界。

Lean 核两态最小值、均值符号、方差、共用行、倾斜代数、熵比较及归一化。概率定理、筛和整体归约为纸面。
