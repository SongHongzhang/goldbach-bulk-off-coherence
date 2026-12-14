# 115 · 中心主弧的二次矩和高阶矩

2026-12-14 · [题面](../README.md) · [截尾](004-truncation.md) · [移位对照](111-arc-degree.md) · [Lean](../lean/CenterMoment.lean)

记 $`H=\log n,\ h=\log H,\ Q=Q_n,\ Y=\log Q=2h+O(1)`$。沿用 111 的 $`u,K_c`$，写 $`[T]=\langle u,Tu\rangle`$。沿用 004 的奇异级数，置

```math
 w(a)=\frac{\mu^2(a)}{\varphi(a)},\quad
 A(x)=\sum_{a\mid n,\ a\le x}w(a),\quad W=A(n),\quad
 B=\prod_{p\nmid n}\left(1-\frac1{(p-1)^2}\right),\quad
 \mathfrak S(n)=BW.
```

对所有充分大的偶数有一致的纸面估计

```math
 \|K_cu\|_2^2
 = B\sum_{d\le Q,\ (d,n)=1}w(d) A(Q/d)^2+O(W)
 \asymp h\mathfrak S(n). \qquad (1)
```

这里 $`B\asymp1`$。与移位主弧的有界二次矩相比，中心项至少大一个 $`h`$ 因子。还可以保留每条边的截断。设 $`r\ge2`$ 是固定整数，$`d_0=d_r=1`$，则

```math
 [K_c^r]=B\sum_{\substack{d_1,\ldots,d_{r-1}\le Q\\(d_1\cdots d_{r-1},n)=1}}
 \prod_{j=1}^{r-1} w(d_j)
 \prod_{i=1}^r A\left(\frac Q{d_{i-1}d_i}\right)
 +O_r(WY^{r-2}).\qquad (2)
```

相邻的 $`d_j`$ 之间允许有公因子。公式的来源是两个相邻分母同时含素数 $`p\nmid n`$ 时产生的 $`1/p`$ 项。

## 1. 把素数链换成单位类链

写 $`c_q`$ 为 Ramanujan 和。令 $`X_0,\ldots,X_r`$ 在所用模数的最小公倍数上独立均匀取单位类。定义

```math
 C(\mathbf q)=\mathbb E\prod_{i=1}^r c_{q_i}(X_{i-1}+X_i-n),
 \qquad
 L_b(t,s)=\int_{-b}^b e((t+s-1)v)\,dv .
```

按 [001](001-multiples-of-six.md) 合并分母 1 的两段后，$`K_c(x,y)`$ 正好是 $`H/n`$ 倍的 $`\sum_{q\le Q}c_q(x+y-n)L_{Q/q}(x/n,y/n)`$。因此

```math
 [K_c^r]=\sum_{q_i\le Q}C(\mathbf q)\,I(\mathbf q)+O_r(H^{-2}),
```

其中 $`I`$ 是在 $`[0,1]^{r+1}`$ 上积分各边核 $`L_{Q/q_i}`$ 的乘积，每个内部顶点另乘 $`\rho(t)=\mathbf1_{t>n^{-2/3}}H/\log(nt)`$，截断外定义为零。两个端点的对数权已包含在 $`u`$ 中。逐顶点对 $`(\log x)/n`$ 的素数测度用 [111 第 2 节](111-arc-degree.md) 的 Siegel–Walfisz 估计和分部求和。每点只涉及两个分母，模数至多 $`Q^2`$，连续核及其一阶导数均为 $`O(Q^2)`$，内部权有界且分段单调，所有损失至多为 $`H^{O_r(1)}`$。端点被立方截断删掉的区间可用长度平凡估计。

在 $`L^2[0,1]`$ 上，核 $`L_b`$ 的算子范数至多 1，由零延拓、截取 Fourier 频带、反射再限制得到。它作用于常数 1 的误差至多 $`O(b^{-1/2})`$，由区间指示函数的 Fourier 平方尾界得到。又 $`0\le\rho\le3`$ 且 $`\|\rho-1\|_2\ll H^{-1}`$，因为截断内有 $`|\rho-1|\le3|\log t|/H`$。逐个从右向左将算子和乘法换成恒等算子，得

```math
 |I(\mathbf q)-1|\ll_r H^{-1}+\sum_{i=1}^r\sqrt{q_i/Q} .\qquad (3)
```

## 2. 局部均值中哪些项不可绝对求和

若某个分母含 $`p^a`$ 且 $`a\ge2`$，取最大指数处最左的一条边。固定其左端顶点模 $`p^{a-1}`$ 的类，在全部 $`p`$ 个提升上平均。该边每个本原加性特征的均值为零，前一条边不变，故 $`C(\mathbf q)=0`$。其余情形按素数独立分解。

以 $`Z_i`$ 标记第 $`i`$ 条边选取 $`p`$，令 $`t=1/(p-1)`$。局部多项式为

```math
 P_p(\mathbf Z)=\mathbb E\prod_{i=1}^r
 (1+ Z_i c_p(X_{i-1}+X_i-n)).
```

若 $`p\mid n`$，从端点依次取均值给出 $`P_p=\prod_i(1+t Z_i)`$。否则 $`p\ge3`$，将所选边分成极大连续段，不同段使用不同顶点。单段长度为 $`k`$ 时，其均值为 $`a_k=\langle1,R^k1\rangle`$，其中 $`Rf(x)=\mathbb E_y c_p(x+y-n) f(y)`$。写 $`g(x)=t(1-p\mathbf1_{x=n\bmod p})`$，直接求和得

```math
 R1=g,\quad Rg=tg+pt^2,\quad
 a_0=1,\quad a_1=-t^2,\quad a_k=t a_{k-1}+pt^2 a_{k-2}.
```

于是 $`a_2=t+(p-2)t^3`$，而 $`3\le k\le r`$ 时 $`a_k=O_r(p^{-2})`$。除去所有相邻边对的贡献，写

```math
 P_p(\mathbf Z)=E_p(\mathbf Z)\prod_{j=1}^{r-1}(1+t Z_j Z_{j+1}).
```

右侧乘积与 $`P_p`$ 的系数差绝对值和为 $`O_r(p^{-2})`$。展开各个逆因子的几何级数，$`t\le1/2`$，故 $`E_p-1`$ 的系数按 1 加总次数加权后绝对值和仍为 $`O_r(p^{-2})`$。在所有 $`Z_i=1`$ 时，每条边要求 $`X_i=n-X_{i-1}`$，初始顶点有 $`p-2`$ 种选择，给出

```math
 E_p(\mathbf1)=\frac{p^r(p-2)}{(p-1)^{r+1}(1+t)^{r-1}}=1-t^2.
```

## 3. 截断边界的代价

把 $`E_p`$ 的乘积系数记作 $`e(\mathbf b)`$，各变量的指数对应各 $`b_i`$ 的素因子重数。由上节及 $`\sum_p p^{-2}\log p<\infty`$，

```math
 \sum_{\mathbf b} e(\mathbf b)=B,\qquad
 \sum_{\mathbf b}|e(\mathbf b)|(1+\log(b_1\cdots b_r))\ll_r1 .
```

其余因子给出非负权 $`\prod_i w(a_i)\prod_j w(d_j)`$，其中 $`a_i\mid n`$，$`(d_j,n)=1`$，分母是 $`q_i=b_i m_i`$，$`m_i=a_i d_{i-1}d_i`$。先取 $`m_i\le Q`$。由 Mertens 乘积及 $`\sum_{p\mid n,\ p>Q}1/p\le H/(Q\log Q)`$，

```math
 \sum_{d\le Q,\ (d,n)=1} w(d)\ll Y/W.
```

所以总权至多 $`O_r(WY^{r-1})`$。对固定的 $`i`$，再要求 $`x/2< m_i\le x`$，总权至多 $`O_r(WY^{r-2})`$。事实上，选取接触该边的一个变量 $`d_j`$，固定除 $`a_i,d_j`$ 之外的全部变量。乘积 $`a_i d_j`$ 唯一决定这两项，权正好是 $`w(a_i d_j)`$，一段两倍区间的权和由 [004 第 3 节](004-truncation.md) 知为 $`O(1)`$。其余变量至多贡献 $`W^{r-1}(C Y/W)^{r-2}`$。

固定 $`\mathbf b`$，把 $`m_i\le Q/b_i`$ 放宽到 $`m_i\le Q`$，每项只损失 $`O(1+\log b_i)`$ 个这样的区间。在原范围内，(3) 中的平方根在从上往下的各区间构成收敛几何级数。乘回余因子再求和即得 (2)。

## 4. 二次矩为何不会过小

取 $`r=2`$。把分母唯一拆成支撑在 $`n`$ 上的部分与互素部分，就有

```math
 \sum_{d\le Q,\ (d,n)=1} w(d) A(Q/d)
 =\sum_{q\le Q}w(q)=Y+O(1).
```

最后一式可把 $`w`$ 写成 $`1/q`$ 与乘法函数的 Dirichlet 卷积。后者局部多项式是 $`(1+Z/(p-1))(1-Z/p)`$，取值于 1 时等于 1，系数的绝对对数矩有限。代入调和和公式即可。

由于 $`A\le W`$，平方加权和至多为 $`W(Y+O(1))`$。反向用加权 Cauchy，不小于 $`(Y+O(1))^2/\sum_{d\le Q,(d,n)=1}w(d)\gg WY`$。这证明了 (1)。更精确地，由 004 第 2、3 节的边界估计和 001 中可任取固定对数节省的素数近似，有 $`[K_c]=B A(Q)+O(W/Y)`$。因此

```math
 Y[K_c]-[K_c^2]=
 B\sum_{d\le Q,\ (d,n)=1}w(d)A(Q/d)\big(A(Q)-A(Q/d)\big)+O(W).
```

当 $`n`$ 是 2 的幂时，右侧求和只涉及 $`Q/2< d\le Q`$，故 $`[K_c^2]=\mathfrak S(n)Y+O(1)`$。一般情形需要保留两个截点之差。

## 5. 核验范围

[CenterMoment.lean](../lean/CenterMoment.lean) 在 [009](009-marks.md) 的环境严格通过，公理仅为标准三项。BOC.CenterMoment.twoEdges 和 BOC.CenterMoment.residual 核验两条边的局部总质量及余系数，BOC.CenterMoment.sharp 和 BOC.CenterMoment.gap 核验加权 Cauchy 和截断差恒等式。矩公式、均值替换及渐近结论是纸面证明。

下一步检验移位矩阵 $`D`$ 作用于中心主弧后，能否保持 (1) 的上界。原题仍缺一阶有向下界。
