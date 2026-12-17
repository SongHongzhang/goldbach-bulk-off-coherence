# 733 · 每个右端共享列，二进损失的上下界

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightJackdaw.lean)

[732](732-height-yellowmagpie.md) 先做直和再换基。现在先把不同左端的列合并。**纸面结论**是每个右端每层共用 $`O(\log H\log\log H)`$ 列就够。若只用 $`o(\log\log H)`$ 列，误差对每个充分大的偶数都超支。允许不同组用不同宽度时，平均常数列即可做到零误差。

## 1. 全局整化

沿用 [728](728-height-piapiac.md) 的符号，$`X\le n< 2X`$ 偶，$`N=4X`$，$`H=\log N`$。步为 $`s=\pm2^a`$，$`1\le a\le\lfloor(\log_2 n)/2\rfloor`$，共 $`m`$ 步。写

```math
 x=n-z+s,\quad y=z-s,\quad w=\lfloor N\log x\log y\rfloor,\quad R=Nm.
```

只用 $`x,y,z`$ 在 $`[3,n]`$ 中的奇数。$`p_u`$ 表示素数指示，$`a_u=1-e(T(u)/u)`$，其中 $`T`$ 取自 [724](724-height-dwarfjay.md)。素数给零，合数给模二单位。保留 [729](729-height-blackmagpie.md) 的末九行，只改变第一行。按 $`z`$ 和层号 $`1\le l\le w`$ 分组。每组改成

```math
 [\,2I,\ \mathrm{diag}(a_x),\ a_z V\,],\qquad
 V_{ij}=\xi^{ij},\quad 0\le j< b .
```

行标 $`i`$ 为步在全表中的编号，从零起。取 $`\xi`$ 的阶为两个不同的大于 $`m`$ 的奇素数之积。任意两节点之差是全局单位，因为比值仍有该阶，该阶的分圆多项式在一处为一。故任取 $`c\le b`$ 行及前 $`c`$ 列给出可逆整方阵。域仍为奇阶分圆域。

令 $`t=t_{zl}`$ 为组中左端素数行数。合数行用专列 $`(2,a_x)`$ 做 Bézout 消元，造出一并清掉本行其余项。余下 $`t`$ 行若 $`z`$ 为素数，只剩 $`2I`$。若为合数，置 $`c=\min(t,b)`$，把余下的 $`V`$ 前 $`c`$ 列上下分成 $`P,Q`$，上块为方阵。左乘

```math
 \begin{pmatrix}P^{-1}&0\\ -QP^{-1}&I\end{pmatrix}
```

且在首 $`t`$ 列右乘逆变换以恢复 $`2I`$。前 $`c`$ 张共享列上块变成 $`a_z I`$，下块为零，逐行可与二化为一。若还有更多共享列，则 $`c=t`$，可全清。零宽度直接保留二。未假设整数环是主理想环。

共有 $`r=10B`$ 个非零对角元，除一外全为二。二的个数为

```math
 k'=A-D+\Delta,\qquad
 \boxed{\Delta=\sum_{z,l}(1-p_z)(t_{zl}-b)_+.} \qquad (1)
```

这里 $`B=\sum w`$，$`A=\sum w(p_x+p_y)`$，$`D=\sum wp_x(p_y-p_z)`$。[两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265) 给 $`\exp P_{\lambda,2}=r-(1-2^{-\lambda})k'`$。由单端计数 $`k'\le2A=o(r)`$，729 第 1 至 3 节给两端整幺模换基的最小能量 $`r+2k'`$。

## 2. 逐元组上界

写 $`d=n-z`$，对 $`1\le d\le N`$ 令 $`T_d`$ 为全部不超过 $`\sqrt N`$ 的正负二幂步中使 $`d+s`$ 为正素数的步数（按绝对值截断，指数从一开始）。它支配所有中心和所有层。下证绝对常数 $`C`$ 下的下降阶乘矩界

```math
 \sum_d(T_d)_j\le N(Cj\log j)^j,\qquad
 2\le j\le\lceil\log H\rceil . \qquad (2)
```

固定有序互异的 $`j`$ 步，置 $`P_0=j^9`$，$`U=N^{1/(64j)}`$，$`L=N^{1/8}`$。某个素数值不超过 $`U`$ 的贡献至多 $`jU`$。否则对 $`P_0< p\le U`$，筛去使任一 $`d+s_i`$ 被 $`p`$ 整除的 $`\nu_p`$ 个类。令

```math
 g(p)=\nu_p/p,\quad h(p)=g(p)/(1-g(p)),\qquad G=\sum_{a\le L}h(a).
```

仅在这些素数组成的无平方因子数上乘性延拓，下述求和同限。取 Selberg 平方权

```math
 \lambda_a g(a)=G^{-1}\sum_{a\mid v,\ v\le L}\mu(v/a)\mu(v)h(v).
```

有 $`\lambda_1=1`$ 且 $`|\lambda_a|\le1`$，因为 $`G`$ 包含 $`\prod_{p\mid a}(1+h(p))\sum_{u\le L/a,(u,a)=1}h(u)`$。对 $`a\le L`$ 且 $`a\mid\prod_i(d+s_i)`$ 的权求和再平方，未筛去者各贡献一。中国剩余定理给总和至多

```math
 N\sum_{a,c\le L}\lambda_a\lambda_c g([a,c])+L^4
 = N\sum_{v\le L}\frac1{h(v)}
 \left(\sum_{v\mid a,\ a\le L}\lambda_a g(a)\right)^2+L^4
 =N/G+L^4 .
```

余项逐对至多 $`[a,c]\le L^2`$。中间用了 $`1/g((a,c))=\sum_{v\mid(a,c)}1/h(v)`$，最后用反演。

独立地以概率 $`g(p)`$ 选素数，所得乘积的对数期望至多 $`2j\log U`$，因为 $`\sum_{p\le u}(\log p)/p\le2\log u`$，由阶乘中每个素数至少出现 $`\lfloor u/p\rfloor`$ 次知之。故至少一半质量在 $`L`$ 内，$`G\ge\frac12\prod_p(1-g(p))^{-1}`$。记

```math
 E_i=\sum_{\substack{P_0< p\le U\\ p\mid\prod_{a< i}(s_i-s_a)}}1/p.
```

每个 $`p`$ 恰记录 $`j-\nu_p`$ 次重复。由 $`1-g(p)\le e^{-\nu_p/p}`$ 得

```math
 G^{-1}\le 2(Cj\log j/H)^j\exp\left(\sum_i E_i\right).
```

这里用 $`\sum_{p\le u}1/p=\log\log u+O(1)`$。简证是 Euler 乘积截到 $`u`$ 至少为调和和，改用指数 $`1+1/\log u`$ 时对数差由上述阶乘界控制为 $`O(1)`$，而改变后的乘积至多 $`1+\log u`$。

## 3. 幂步之间的碰撞

均匀无放回选步。固定此前的步，若新步与旧步指数相同却符号相反，奇素数不能整除步差。指数不同而模 $`p`$ 重合，则 $`o_p`$ 即二的乘法阶整除两指数差的两倍。非零倍数的个数给出条件碰撞概率 $`O(j/o_p)`$，因为可用步仍有 $`\asymp H`$ 个。

按递增素数逐个加入 $`E_i`$。每次指数函数的增量至多 $`C\log p/p`$，由上一节的调和估计。因此

```math
 \mathbb E(e^{E_i}-1\mid s_1,\ldots,s_{i-1})
 \ll j\sum_{p>P_0}\frac{\log p}{p\,o_p}
 \ll jP_0^{-1/3}\log P_0.
```

最后在 $`Y< p\le2Y`$ 上，阶至多 $`Y^{1/3}`$ 的素数都整除 $`\prod_{a\le Y^{1/3}}(2^a-1)`$，至多 $`O(Y^{2/3})`$ 个。其余直接用阶下界。逐次条件平均得 $`\mathbb E\exp(\sum E_i)\ll 1`$。步元组至多 $`(CH)^j`$ 个，合计的 $`L^4+jU`$ 误差为 $`N^{1/2+o(1)}`$，证得 (2)。

取 $`j=\lceil\log H\rceil`$，$`b=\lceil C_0 j\log j\rceil`$。因 $`(t-b)_+(b-j+1)^{j-1}\le(t)_j`$，绝对常数 $`C_0`$ 足够大时

```math
 \sum_d(T_d-b)_+\ll Nb e^{-4j}=o(N/H).
```

每个 $`d`$ 至多有 $`NH^2`$ 层，故 $`\Delta=o(Rn)`$ 一致成立。任意固定 $`0< \delta< 1`$ 下取 $`\lceil H^\delta\rceil`$ 列也够。

## 4. 固定宽度会失败

取 $`Q=\prod_{p\le\sqrt{\log H}}p=H^{o(1)}`$。只看 $`n/3\le d\le n/2`$ 中满足

```math
 d\equiv1\pmod2,\qquad d\equiv n\pmod3,\qquad d\equiv0\pmod{Q/6}
```

的一个类。此时 $`z=n-d`$ 为奇合数，所有步均在内段，公共层数 $`\gg NH^2`$。每对正负幂至少有一个使 $`n+s`$ 不被三整除，故至少半数步给出 $`d+s`$ 模 $`Q`$ 的既约类。用 [Montgomery–Vaughan 推论 11.19](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=24)，两端点都与 $`N`$ 同阶，模数小于端点的对数。取差并扣除 $`O(\sqrt N H^2)`$ 的高次幂权，每个这样的步给出 $`\gg N/(\varphi(Q)H)`$ 个素数。

记题定步中左端为素数的步数为 $`t(d)`$。本类上

```math
 \sum_d(t(d)-b)_+\gg N/\varphi(Q)
 \quad\text{若}\quad b=o(\log\log H),
```

因为扣去的至多是 $`O(bN/Q)`$，且 $`Q/\varphi(Q)\gg\log\log H`$。乘公共层数，得到 $`\Delta/(Rn)\to\infty`$。

## 5. 变宽的选择

只用 $`N^{1/64}`$ 以内的小素数。把该阈值以下及等于阈值的正整数全部留下，以上的数只留未被这些素数整除者。到 $`2N`$ 共 $`O(N/H)`$ 个，由第 2 节单变量平方筛即得（取 $`j=1,P_0=1`$，区间长度换成 $`2N`$）。每个 $`d`$ 按留下的 $`d+s`$ 个数分列，宽度之和为 $`O(N)`$ 且 $`\Delta=0`$。再用第 3 节的宽度截顶仍有 $`\Delta=o(Rn)`$。这说明固定宽度的反例不会阻止按小素数调配。

**与原题的距离。** (1) 给出的读数为 $`(r+2A-E_{\min})/(2R)=(D-\Delta)/R`$。误差只朝不利方向，若能证明新矩阵的能量上界 [729 式 (3)](729-height-blackmagpie.md)，仍足够。共享不提供这个上界。下一步核两端能否同时共享，按步长预设分列，每个端点只保留约一半列。

Lean 核局部计数、整消元恒等式、下降阶乘尾界和预算等。对 64 至 254 的全部偶数在十六元域上以零一代表失活和可用，按权分层对所有非空组及宽度一至步数做消元，核 257,160 张矩阵。一般整化与筛估计为纸面证明。
