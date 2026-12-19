# 817 · 真素数上二幂邻点的次数矩与两张稀疏反射表

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepDegree.lean)

[816 式 (5)](816-height-onefold.md) 中，第二端已经回到真素数。先用小素数同时筛两端，就能预先分配 $`O(n/\log n)`$ 个坐标。两张表都在这些坐标上做反射，之后两端只需投影到真素数。**中心配对全部保留。** 邻点一侧还可限制每个顶点使用的坐标数，损失随上限迅速下降。

## 1. 两端同时筛

令 $`H=\log n`$，$`L=\lfloor(\log_2 n)/2\rfloor`$，$`S=\{\pm2^i:1\le i\le L\}`$，$`m=2L`$。以下考虑充分大的偶数。取 $`z=n^{1/128}`$。在 $`[3,n]`$ 内的奇数中，保留不超过 $`z`$ 的数，以及没有不超过 $`z`$ 的素因子的数，组成 $`V`$。对任意 $`A\subseteq V`$，定义

```math
 d_A(y)=\#\{s\in S:n+s-y\in A\},\quad
 C_A=\{y\in A:n-y\in A\},\quad
 F(n)=\exp\left(\sum_{p\mid n}\frac1p\right)\ll\log H .
```

这里及下文 $`p`$ 取素数。最后一界在 $`H`$ 处截开，小素数用倒数和，大素数至多 $`H/\log H`$ 个。对每个整数 $`j\ge1`$，以绝对常数 $`C`$ 有下降阶乘矩界

```math
 \boxed{\begin{aligned}
 \sum_{y\in A}(d_A(y))_j&\le\frac nH(Cj\log(2j))^j,\\\sum_{y\in C_A}(d_A(y))_j&\le\frac{n F(n)}{H^2}(Cj\log(2j))^j .
 \end{aligned}} \qquad (1)
```

零阶分别为 $`O(n/H)`$ 和 $`O(nF(n)/H^2)`$。特别地，对所有真奇素数组成的 $`P`$，

```math
 \sum_{y\in P}d_P(y)^2\ll n/H .
```

只须证 $`A=V`$。零阶用 [733 第 2 节](733-height-jackdaw.md) 的一、二点平方筛，筛到 $`z`$，先单列某个值不超过 $`z`$ 的至多 $`2z`$ 个位置。二点禁类为 $`0,n`$，重复只付 $`F(n)`$。

## 2. 新步还可能撞到零类

先取 $`1\le j\le H/(2000\log H)`$。固定有序互异步 $`s_1,\ldots,s_j`$，筛 $`y,n+s_i-y`$，第二式再筛 $`n-y`$。记初始式数 $`b=1,2`$，总式数 $`k=j+b`$。单列某个值不超过 $`z`$ 的至多 $`kz`$ 个位置。余下用

```math
 P_0=k^9,\qquad U=n^{1/(64k)}\le z,\qquad M=n^{1/8}.
```

有 $`P_0< U`$。对 $`P_0< p\le U`$，禁类为零、可选的 $`n`$ 及各 $`n+s_i`$，相异个数为 $`\nu_p`$。733 的平方权仅用这些类的数目和中国剩余定理。截断到 $`M`$，主项至多 $`2n\prod_p(1-\nu_p/p)`$，因为以概率 $`\nu_p/p`$ 独立选素数，乘积的对数期望至多 $`2k\log U< (\log M)/2`$。余项至多 $`M^4`$。

每个新类重复一次只付一次。它不能与可选的 $`n`$ 相撞，因为步只有二因子。写

```math
 E_i=\sum_{\substack{P_0< p\le U\\ p\mid(n+s_i)\prod_{a< i}(s_i-s_a)}}\frac1p .
```

用 $`1-t\le e^{-t}`$ 和素数倒数和，每元组贡献至多

```math
 n F(n)^{b-1}\left(\frac{Ck\log k}{H}\right)^k
 \exp\left(\sum_i E_i\right)+n^{1/2}+kz .
```

均匀无放回取步。对 $`p\le H^4`$，已知先前各步后，撞到某一旧步的总概率为 $`O(j/o_p)`$，$`o_p`$ 为二模 $`p`$ 的乘法阶。确实同指数反号不会撞，异指数的非零差必须是 $`o_p/(o_p,2)`$ 的倍数。撞到零类时，对每种符号最多允许一个指数类，概率另加 $`O(1/o_p+1/H)`$。分母仍有 $`\asymp H`$ 个可选步。

按递增素数累乘，命中时指数积的增量至多 $`O(\log p/p)`$。用 733 第 3 节按阶分段的估计，小素数部分的条件平均至多

```math
 1+O\left(j\sum_{p>P_0}\frac{\log p}{p\,o_p}
 +\frac1H\sum_{p\le H^4}\frac{\log p}p\right)
 =1+O\left(jP_0^{-1/3}\log P_0+\frac{\log H}H\right).
```

大于 $`H^4`$ 的部分，每步倒数和至多 $`k\log(2n)/(H^4\log(H^4))`$，因被除的整数非零且绝对值至多 $`(2n)^k`$。逐次条件平均，全部指数因子的平均为 $`O(1)`$。至多 $`(CH)^j`$ 个元组，余项合计 $`O(n^{0.51})`$。多出的 $`b`$ 次幂中 $`(Ck\log k)^b`$ 可吸收到 $`C^j`$。更大的 $`j`$ 直接用零阶和 $`d_A(y)\le m\ll j\log(2j)`$，证得 (1)。

## 3. 坐标和投影

给每个 $`y\in V`$ 分配坐标 $`(y,s)`$，只分配 $`s\in S\cup\{0\}`$ 且 $`n+s-y\in V`$ 的那些。总维数为 $`|C_V|+\sum_V d_V\ll n/H`$。在零步与非零步各自的坐标上取

```math
 (y,s)\longmapsto(n+s-y,s),
```

在另一部分置零，得两个部分置换 $`R_0,R_1`$。令 $`Q`$ 为对角投影，保留 $`y\in P`$ 的所有坐标。两点距离一，分别在两个点施同一个整映射 $`Q`$。每一张 $`QR_iQ^t`$ 的非零 Smith 因子全是一，故任意域的秩为

```math
 r_0=|C_P|,\qquad r_1=\sum_{y\in P}d_P(y).
```

无序非自环计两次，自环只计一次。没有在两点之间做收缩。坐标按预筛分配，未输入真实配对数。

还可以只删非零步中任一端 $`d_V>B`$ 的边。对大 $`B`$ 取 $`j=\lfloor cB/\log(2B)\rfloor`$，$`c>0`$ 足够小。用 $`(d)_j\ge d(B-j+1)^{j-1}`$ 对 $`d>B`$ 成立，(1) 给出损失至多

```math
 2\sum_{d_V>B}d_V\ll (n/H)\exp(-c'B/\log(2B)).
```

再删与 $`C_V`$ 相接的非零步，损失由第二式控制在 $`O(nF(n)/H^2)`$。因而可让两类边连顶点都不共用，完整保留中心。固定 $`B`$ 的第一项归一后只能保证小，不能称为趋零。

## 4. 从原读数核对系数

取完全未删的表。记 $`X=H^{18}`$，

```math
 S_X(v)=\sum_{d\le X}\frac{\mu(d)^2 c_d(v)}{\varphi(d)^2},\quad
 \bar S_X=\frac1m\sum_{s\in S}S_X(n+s),\qquad
 B(v)=\frac{H^2}n\#\{(y,x)\in P^2:y+x=v\}-S_X(v).
```

[816](816-height-onefold.md) 的 $`a,p,u=a-p,T,\lambda_n`$ 不变。对 $`v=n`$ 或 $`n+s`$，有

```math
 \frac{H^2}{105^2 n}\sum_y a_y u(v-y)
 =B(v)+O(\log H/H).
```

真表乘积的三个标记每个和数只改 $`O(1)`$。交叉项中，先限 $`\sqrt n\le y,v-y\le n`$，其余按 $`|p|\ll X/H`$ 只花 $`O(\sqrt n X/H)`$。在模 $`d`$ 的单位类上按 [814 第 2 节](814-height-arcband.md) 的 Siegel–Walfisz 估计分部求和，余项可省任意对数幂，因为模数、类数和权重变差都至多对数幂。由本原频率展开，

```math
 \sum_{r\bmod d,\ (r,d)=1}c_d(v-r)=\mu(d)c_d(v).
```

故交叉主项为 $`105^2S_X(v)\int dy/(\log y\log(v-y))`$。在上述截段中，两个对数都至少为 $`H/2`$，且 $`\int_0^n\log(n/t)\,dt=n`$，故积分为 $`nH^{-2}(1+O(1/H))`$。与 [753 第 2 节](753-height-rosypipit.md) 一样，短和绝对值之和与归一素数对数均为 $`O(\log H)`$，前者按素数展开，后者用二点筛。

令 $`B_i`$ 为 $`B(n\pm2^i)`$ 的平均。[766 第 2 节](766-height-disjoint.md) 与 [768 第 3 节](768-height-centered.md) 的两符号能量相加为 $`4D`$，故

```math
 D=\frac{2\cdot105^2LnWY^2}{H\zeta(2)}
 (1+O(\log H/H)),\qquad
 U=\sum_q q\varphi(q)=\frac{WY^2}{\zeta(2)}(1+O(H^{-2})).
```

后一式展开 $`\varphi(q)/q=\sum_{d\mid q}\mu(d)/d`$ 即得。代入 $`\lambda_n=HLU/D`$ 和 816 第 5 节的二阶差，得到

```math
 \lambda_n\sum_y a_yT(y)
 =\frac12\left((1-1/L)B(n)
 -\frac{\sum_{i=1}^L B_i+B_1-2B_L}{L}\right)
 +O((\log H)^2/H).
```

首步多扣一次，末步实际为正。现在才把这些端点修正收到误差内。写

```math
 \boxed{\mathcal R=\frac{H^2}{mn}(mr_0-r_1)-S_X(n)+\bar S_X,\qquad
 \lambda_n\sum_y a_yT(y)=\frac{\mathcal R}{2}
 +O((\log H)^2/H).} \qquad (2)
```

因此足以证明

```math
 \boxed{\text{待证}\qquad\mathcal R\ge-1/4608
 \quad\text{对每个充分大的偶数成立。}} \qquad (3)
```

这里给误差留了余量。中心没有换成完整奇异级数。小素数预筛只负责分配坐标，(2) 必须在真表上使用。

**核验和下一步。** 一般估计为纸面证明。Lean 辅助核验下降阶乘、截尾、步反射、端点系数和阈值。整数实验在 16 至 6000 的全部 2,993 个偶数上轮换使用 3、5、7、11、13 的筛限，核 13,672,331 个候选坐标、77,818 项尾部不等式和全部首末系数，另核 2,080 个 Ramanujan 和等式。下一步检验能否把 (2) 的不等权秩同时放在一个整张量上，不为每个中心坐标复制 $`m`$ 份，并核实这样能否得到方向。
