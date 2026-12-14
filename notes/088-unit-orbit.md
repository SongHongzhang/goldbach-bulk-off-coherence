# 088 · 保留中心项的单位群平均

2026-12-14 · [题面](../README.md) · [Lean](../lean/OrbitTransfer.lean)

[069](069-progression-projection.md) 给任意偶余类的误差为 $`O(k/h)`$。[084](084-shift-projection.md) 在零余类上得到 $`O(h^{-6})`$。这里把后一精度用于任意偶余类的**必要条件**。允许更换实际取平均的余类，但保留原来指定的中心表达式，包括非共轭特征的交叉项。

## 1. 结论

沿用 069 第 1 节的区间、步长和完整零点表。令 $`H=\log n`$、$`h=\log H`$、$`k=\log h`$、$`C=1/1152`$，并记

```math
 P(r)=\mathop{\rm Avg}_{x\le m\le x+y,\ m\equiv r\bmod D} J(m)/m,
 \qquad g=(D,t).
```

对每个指定的偶数 $`t`$，存在 $`M\mid D/g`$，满足 $`\log M\ll h^{4/7}k`$。在下列互异余类中，至少一半满足

```math
 \begin{gathered}
 (r,D)=g,\qquad r\equiv t\pmod{gM},\\[3pt]
 P(r)=U_D(x;t)+O(h^{-6}).
 \end{gathered}
 \qquad (1)
```

上行的余类数为 $`\varphi(D/g)/\varphi(M)`$，允许只有一个。于是若区间内所有偶数均满足冻结下界，必有

```math
 U_D(x;t)+C\ge -O(h^{-6})
```

对所有偶余类同时成立。在 (1) 中并未保证 $`r=t`$ 可以充当好余类。

## 2. 在整个单位群上平均移位代价

取模 $`D`$ 的均匀随机单位 $`u`$。在 [084 第 1 节](084-shift-projection.md) 中把数列改为 $`m\equiv ut\bmod D`$，每个保留的加法频率多出因子 $`e(-aut/q)`$。所有原来的投影误差不变，中心恰为 $`U_D(x;ut)`$。下面给出非负函数 $`E`$，使

```math
 |P(ut)-U_D(x;ut)|\le O(h^{-6})+E(u),
 \qquad \mathbb E_u E(u)\ll H^{-1}.
 \qquad (2)
```

只把投影后留下的移位项计入 $`E`$。固定一个符号和指数，记 $`v=ut\pm2^j`$。余弦平均长度最多分两段，各段所占比例至多一，可以分别用完整移位平均作上界。下述估计均与指数和符号无关。

**含零点的配对。** 两端导子都整除 $`D`$。取一个非主端导子的奇部 $`d_o`$，设 $`R`$ 为两端导子的最小公倍数，$`b=R/(R,v)`$。由 [068 第 3 节](068-conductor-blocks.md) 和 [059 第 3 节](059-exterior.md)，$`\log d_o/h\to\infty`$。用 [065 式 (6)](065-unit-average.md) 得

```math
 \left|\sum_{q\mid D}C_q(v)\right|\ll h b^{-1/3}.
```

这里可取区间内的实际移位代表使用 065，因为左端只依赖余类，且 $`R\mid D`$。若 $`b>H^6`$，上界为 $`O(h/H^2)`$。否则 $`a=d_o/(d_o,v)`$ 整除 $`b`$，且

```math
 ut\equiv\mp2^j\pmod{d_o/a}.
```

右端为单位，给定 $`a`$ 后，$`u`$ 至多取模 $`d_o/a`$ 的一个单位类。单位群降模满射，故小商事件的概率至多

```math
 \sum_{\substack{a\mid d_o\\a\le H^6}}
 \frac1{\varphi(d_o/a)}
 \ll H^9/\sqrt{d_o}\ll H^{-3}.
```

乘上平凡界 $`O(h)`$ 仍足够。各对费用按 Beta 绝对上界和 [066](066-conductor-gap.md) 的有界单端权和相加。

**两个极点。** 对平方自由 $`q\mid D`$，有 $`\mathbb E|c_q(v)|\le 2^{\omega(q)}`$。模二的局部模长为一。奇素数整除 $`t`$ 时局部模长为一，否则以 $`1/(p-1)`$ 的概率为 $`p-1`$，其余情况为一。不同素数由中国剩余定理独立。故辅助弧与题面主弧之差的平均绝对值至多为常数乘

```math
 q_0^{-1/2}\sum_{q\ {\rm squarefree}}
 \frac{\sqrt q\,2^{\omega(q)}}{\varphi(q)^2}
 \ll H^{-1},
```

其中级数的欧拉因子为 $`1+O(p^{-3/2})`$。把各移位对应的这些绝对值按权相加即得 (2)。

## 3. 哪些乘子保留原来的中心

对导子 $`d_i\mid D`$ 的端点，写 $`w_i=H(1-\Re\rho_i)`$、$`b_i=d_i/(d_i,t)`$。极点取 $`w_i=0`$。仅保留

```math
 w_i\le8k,\qquad b_i\le h^{24},
 \qquad M=\mathop{\rm lcm}_{i\ {\rm retained}} b_i .
```

每个 $`b_i\mid D/g`$。066 的密度界给出保留数 $`O(h^{4/7})`$ 以及 $`\sum_{w_i>8k}e^{-w_i}\ll h^{-52/7}`$。因此 $`\log M\ll h^{4/7}k=o(h)`$，删去大 $`w_i`$ 对中心的代价为 $`O(h^{1-52/7})`$。若有一端 $`b_i>h^{24}`$，因 $`(d_i,ut)=(d_i,t)`$，相应配对在中心的商为 $`b_i`$ 的倍数，由 065 总共再损失 $`O(h^{-7})`$。

取 $`u\equiv1\bmod M`$。对每个保留端点都有 $`ut\equiv t\bmod d_i`$。由 069 第 3 节，保留配对的投影系数是 $`C_R(t)\mathfrak S_D(t)/\mathfrak S_R(t)`$。第一项只看模 $`R`$ 的像，其余两项和冻结主弧只看最大公因数。故在整个子群上

```math
 U_D(x;ut)=U_D(x;t)+O(h^{-6}).
```

子群占比为 $`1/\varphi(M)`$。由 (2)，其中至少一半满足 $`E(u)\ll\varphi(M)/H=o(h^{-6})`$。把 $`t`$ 除以 $`g`$ 后是模 $`D/g`$ 的单位，故该子群等重映到 (1) 上行的全部余类。误差上界可以直接用于这些好乘子的像，得到 (1)。

## 4. 低值的个数

若 $`U_D(x;t)+C\le-1/h`$，则好余类中 $`P(r)+C\le-1/(2h)`$。由 [011 第 1 节](011-square.md) 的两个估计相减，素数对的对数权和为 $`O(nh)`$。由 [056 第 3 节](056-progression-spread.md) 的主弧展开及绝对系数和，主弧系数也为 $`O(nh)`$。全圆分解和去截断因而给出 $`|J(m)/m|\ll h`$。每个好余类有 $`\asymp y/D`$ 项，其中违反下界的比例至少为常数乘 $`h^{-2}`$。违反点总数至少为常数乘

```math
 \frac y{Dh^2}\frac{\varphi(D/g)}{\varphi(M)} .
```

这仍以找到真实低值为前提。Lean 4.36.0 严格通过 BOC.OrbitTransfer.index、BOC.OrbitTransfer.keep、BOC.OrbitTransfer.many，仅用标准公理。它们分别核验子群大小、保留端点的同余和至少一半的计数。解析估计和对原题的推论仍是纸面结果。
