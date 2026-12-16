# 341 · 允许二进分母后，稳健秩证书的精确门槛

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightDyad.lean)

把 [339](339-height-five.md) 的全部抽样结果作直和，可以应用 [OpenAI 12 月 11 日稿的秩下界及其证明](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L519)。下面求出这一用法的精确极限，包括整数取整。结论适用于任意零一对角矩阵。

## 1. 把概率换成等权计数

先按真实的 $`T`$ 定好树深 $`d`$。将单叶的行、移位号和预抽公平位全部展开，连同修正及常数项，总共 $`O(nH)`$ 个原子。取 $`n^2\le B<2n^2`$，其中 $`B`$ 为 2 的整数次幂。各原子的累计概率乘 $`B`$ 后向下取整，相邻之差为复制次数，恰有 $`B`$ 份。单叶总变差 $`O(H/n)`$，独立抽取后总变差至多

```math
 O(3^d H/n)=o(1).
```

这是逐叶替换概率的三角不等式。每片叶子在词里的所有副本仍使用同一个样本。对每组输入，取 339 的五阶乘积在第 4 行第 1 列的数，作 $`r=B^{3^d}`$ 阶对角阵 $`D`$。它是两点上的直和，非零 Smith 项都是 1，故按 [12 月 14 日稿的两点公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，非零时局部值的指数恰为接受数。若原题沿无界偶数列失败，沿该列最终有 $`\mathrm{rank}(D)/r\le1/4+o(1)`$。

## 2. 问题与精确答案

对任意正整数 $`r`$，令 $`D`$ 为零一对角阵。允许任选整数 $`b\ge0,\ q\ge 2b+4`$，要求

```math
 I_r=Z+G+E,\quad Z=LDR,\qquad
 Z\in 2^{-b}\mathbb Z^{r\times r},\quad
 G\in 2^q\mathbb Z^{r\times r},\quad
 \|E\|_F^2\le r/2. \qquad (1)
```

可以要求 $`L`$ 为整数、$`2^bR`$ 为整数。令 $`s_0=\lfloor r/2\rfloor+1`$。则 (1) 可行当且仅当

```math
 \boxed{\mathrm{rank}(D)\ge
 k_*(r)=\min\{\lceil r/2\rceil,\ \lfloor2s_0/3\rfloor+1\}.} \qquad (2)
```

由于 $`k_*(r)>r/3`$，对每个充分大偶数构造 (1) 即够。只用整数时门槛是 $`\lceil r/2\rceil`$。确实，模 2 后 $`I=Z+E`$，而 $`E`$ 的模 2 秩至多为奇数项数，后者至多为能量 $`r/2`$。取足够多的对角 1 也就达到这一门槛。

## 3. 必要性与等号

写 $`B_0=Z+G,\ s=\mathrm{rank}(B_0),\ k=\mathrm{rank}(Z)`$。在核上 $`E`$ 为恒等，故 $`s\ge r/2`$。若取等，正交补上的误差必为零，因而 $`B_0`$ 是正交投影。在其像上 $`Z=I-G`$，右边行列式为奇数，故 $`k\ge s`$。

其余情形 $`s\ge s_0`$。按 11 日稿的子式论证，任一非零的 $`s`$ 阶子式的绝对值在

```math
 2^{q(s-k)-bk}\quad\text{与}\quad
 (1+\sqrt{r/(2s)})^s\le 2^s
```

之间。下界来自按行展开时至多选 $`k`$ 行来自 $`Z`$，上界来自子矩阵的 Frobenius 范数及奇异值的几何均值。故 $`(q-1)s\le(q+b)k`$，由 $`q\ge2b+4`$ 得 $`3k>2s`$。两种情形合并即得 (2) 的必要性。

## 4. 用两组中间坐标达到门槛

只需实现 (2) 第二项。写 $`s_0=3t+1+c`$，$`0\le c\le2`$。若 $`t=0`$，直接取 $`s_0`$ 个对角 1。否则令 $`m=t+1`$，取整数 $`a\ge4`$ 使 $`A=2^a`$ 满足 $`A^2\ge8m`$。取 $`b=at,\ N=2^b,\ q=2b+4`$。

下标从 0 至 $`t`$，写 $`V_{ij}=A^{i-j}`$，$`U`$ 为其含对角的上三角部分，$`C=V-U`$。于是 $`V`$ 秩一，$`C`$ 的末列为零，各项被 16 整除。令 $`P`$ 删去末坐标。在维数 $`t,t,m`$ 的三组坐标上取

```math
 \begin{aligned}
 Z(x,y,z)&=(x-y/N,\ y-Pz/N,\ Uz+N^2CP^{\mathsf T}x),\\[2pt]
 G(x,y,z)&=(0,0,-N^2CP^{\mathsf T}x).
 \end{aligned}
```

第三组输出恰为前两组输出分别乘 $`N^2CP^{\mathsf T},NCP^{\mathsf T}`$ 再加 $`Vz`$，因为 $`CP^{\mathsf T}P=C`$。所以秩为 $`2t+1`$。取前两组输出加上 $`\sum_j A^{-j}z_j`$ 作中间坐标，左因子为整数，右因子分母整除 $`N`$。误差能量为

```math
 \frac{2t}{N^2}+\sum_{j=1}^{t}(m-j)A^{-2j}
 \le\frac{2(m-1)}{N^2}+\frac m{A^2-1}<\frac12.
```

再直和 $`c`$ 个恒等坐标与 $`r-s_0`$ 个零坐标，后者每个花费 1。总误差平方小于 $`r/2`$，总秩正好为 $`2t+1+c=\lfloor2s_0/3\rfloor+1`$。只要 $`D`$ 有相应数量的 1，把中间坐标安放在那里即可。

这说明二进分母确实允许节约秩，也说明仅仅允许任意混合、任意选取接受行，尚无独立的算术收益。下一步在读完全部输入前寻找能比较的部分轨道，先检验中心与移位共用实际端点时的总质量。

[HeightDyad.lean](../lean/HeightDyad.lean) 严格核验十条有限声明，涉及取整、子式指数的推论、等号时的单射、门槛、消元和误差预算。完整秩论证、概率换算与原题归约为纸面证明。原题未证。
