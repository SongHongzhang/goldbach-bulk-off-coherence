# 515 · 固定任意中心，真实系数和局部模型的短除数行和相合

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightManakin.lean)

[514](514-height-cotinga.md) 的均方允许孤立例外。现在固定 [511](511-height-anhinga.md) 两表中任一偶数 $`v`$，不作中心平均。记 $`H=\log n,h=1+\log H,T=n/H^8`$。取任意区间 $`I\subset[T,v-T)`$，固定 $`0<\epsilon<1/4`$。在 $`a\ge1`$ 处保留一整列

```math
 C_a(P,I)=\sum_{\substack{x+ap=v,\ ap\in I\\x,p\ {\rm prime},\ p>P}}\log x\log p,\qquad
 L_a(P,I)=\frac{S_a}a\int_I [y>aP]\,dy,\qquad Z_a=C_a-L_a ,
```

其中 $`S_a=\mathfrak S_{1,a}(v)`$ 用 [490](490-height-kittiwake.md) 的局部乘积。下标 $`a`$ 是 [514](514-height-cotinga.md) 中保留的乘数。对每个固定 $`A>0`$ 和非负整数 $`j`$，取足够大的 $`B=B(A,j,\epsilon)`$，$`Q=\sqrt n/H^B`$。则

```math
 \boxed{\sum_{d\le Q/n^\epsilon}\tau(d)^j
 \sup_{I,\ n^\epsilon\le P\le Q/d}
 \left|\sum_{d\mid a}Z_a(P,I)\right|\ll nH^{-A}.} \qquad (1)
```

区间和截点可逐行选。行和取完才取绝对值。系数 $`a`$ 本身可以大于平方根。

取 $`n^\epsilon\le D,\ n^\epsilon\le P,\ DP\le Q`$，写 $`M_D(a)=\sum_{d\le D,\ d\mid a}\mu(d)`$。有

```math
 \boxed{C_1=|I|\mathfrak S(v)-\sum_{a>D}M_D(a)Z_a+O(nH^{-A})
 =|I|\mathfrak S(v)-\sum_{a>D}M_D(a)C_a+O(nH^{-A}).} \qquad (2)
```

在 $`I=[T,v-T)`$ 时，$`C_1`$ 就是截尾后的真实素数配对。故在 511 式 (2) 中可把 $`U_v`$ 换成这里的任一尾和，损失 $`O(n/H^4)`$。原来的 $`D`$ 在此换成了更短的自由参数。比如可取 $`D=n^{1/5},P=n^{3/10}/H^B`$。这里只用素数分布定理控制短除数行，没有为 $`a=1`$ 单独得到误差界。

## 1. 先除去整行公因子

暂把 $`p>P`$ 换成整数 $`t>P`$，权换为 von Mangoldt 函数 $`\Lambda(t)`$。令 $`y=v-x`$，对每个 $`d\mid y`$ 有

```math
 \sum_{t\mid y/d,\ t>P}\Lambda(t)
 =\log(y/d)-\sum_{t\le P,\ dt\mid y}\Lambda(t). \qquad (3)
```

这是在同一 $`y`$ 处的相交。模数为 $`dt`$，即便 $`(d,t)>1`$ 也不用最小公倍数。先除 $`d`$ 这一步保留了重数。

换回标记素数时，各行总损失有幂节省。对每个 $`t=p^k>n^\epsilon,\ k\ge2`$，先按 $`y=tu`$ 计数，$`d\mid u`$，单个 $`u`$ 上行权和至多 $`\tau(u)^{j+1}`$。用固定次除数矩和 $`\sum_{k\ge2,p^k>n^\epsilon}1/p^k\ll n^{-\epsilon/3}`$ 即可，后者可抽出三分之一次幂。这里及下文，$`\tau(u)^b\le\tau_{2^b}(u)`$ 可在每一素数幂上把 $`b`$ 个指数按水平集编码成 $`2^b`$ 个非负整数之和。

记 $`E(q)`$ 为 $`x\le 2n`$ 的素数对数和在单位类上的误差绝对值对余类及上端点的最大值。由 [Bombieri–Vinogradov 定理，Sedunova 定理 1.1](https://www.numdam.org/item/10.5802/pmb.24.pdf#page=2)，可使 $`\sum_{q\le Q}\tau(q)^j E(q)\ll nH^{-A-4}`$。确实，先对 $`\Lambda`$ 用原定理，逐模去素数幂的代价 $`O(\sqrt n H^2)`$ 由加大 $`B`$ 吸收。再用 Cauchy 及 $`E(q)\ll nH/q`$、固定次除数矩即可。

对 (3) 第一项分部求和至多多付 $`O(H)`$。第二项中固定 $`q=dt`$ 的全部权不超过 $`\tau(q)^j\sum_{t\mid q}\Lambda(t)=\tau(q)^j\log q`$。非单位类无解，因为 $`x>T>Q`$。因此真实行和在 (1) 的总误差内等于

```math
 \frac{[(d,v)=1]}{\varphi(d)}
 \int_I\left(\log(y/d)-
 \sum_{\substack{t\le P\\ (t,v)=1}}
 \frac{\varphi(d)\Lambda(t)}{\varphi(dt)}\right)dy . \qquad (4)
```

## 2. 保留两个常数修正

置 $`\gamma`$ 为 Euler 常数，并记

```math
 B_v(d)=\sum_{\ell\mid v}\frac{\log\ell}{\ell-1}
 -\sum_{\ell\nmid dv}\frac{\log\ell}{(\ell-1)^2},
```

此处 $`\ell`$ 只遍历素数。若 $`(d,v)=1`$，(4) 括号为

```math
 \log\frac y{dP}+\gamma+B_v(d)+O_R(H^{-R}) \qquad (5)
```

对任意固定 $`R`$ 成立。事实上模一的素数定理带任意负次对数余项，分部求和给 $`\sum_{t\le P}\Lambda(t)/t=\log P-\gamma+O_R(H^{-R})`$。常数由 $`-\zeta'(1+s)/\zeta(1+s)-1/s`$ 在零处的极限确定，也可直接对部分和作 Mellin 积分。

从这条和中去掉 $`\ell\mid v`$ 的全部幂会扣去 $`\log\ell/(\ell-1)`$。若 $`\ell\mid d`$，$`\varphi(d)/\varphi(d\ell^k)=\ell^{-k}`$，没有变化。其余素数的系数从 $`\ell^{-k}`$ 变为 $`1/\varphi(\ell^k)`$，各幂合计增加 $`\log\ell/(\ell-1)^2`$。前一修正截尾至多 $`O(H/P)`$，后一修正的尾 $`O(P^{-1/2})`$，后者从 $`\ell^{-k}/(\ell-1)`$ 抽出 $`\ell^{-k/2}`$。因 (4) 内有负号，得到 (5)。取 $`R`$ 足够大可合计误差。

## 3. 在系数轴上重算常数

对 $`(d,v)>1`$，所有 $`S_{db}`$ 为零。其余情形用 [514 第 4 节](514-height-cotinga.md) 的积性函数 $`r`$，有 $`S_{db}=S_d\sum_{c\mid b}r(c)`$。在 $`z=y/(dP)\ge T/Q`$，模型行的被积函数为

```math
 \frac{S_d}d\sum_{c< z}\frac{r(c)}c\sum_{m< z/c}\frac1m
 =\frac{S_d}d\sum_{c\ge1}\frac{r(c)}c
       (\log z+\gamma-\log c)+O_R(H^{-R}/d).
```

取整误差 $`O(c/z)`$。延伸时 $`1+\log(c/z)\ll(c/z)^{1/2}`$ 对 $`c\ge z`$ 成立，且 $`\sum |r(c)|/\sqrt c\ll 2^{\omega(v)}=n^{o(1)}`$。于是余项确有幂节省。又

```math
 S_d\sum_c r(c)/c=d/\varphi(d),\qquad
 \frac{\sum_c r(c)(\log c)/c}{\sum_c r(c)/c}
 =\sum_\ell\frac{r(\ell)\log\ell}{\ell+r(\ell)}=-B_v(d).
```

第一式是 514 的局部均值，第二式按对数的加性展开绝对收敛的乘积。两处常数都与 (5) 匹配，故得 (1)。

## 4. 在同一个系数处作收缩

把整除表 $`A_{d,a}=[d\mid a]`$ 看成整数映射，先把分解 $`a=dt`$ 的公共指标放在同一点。再用行向量 $`(\mu(d))_{d\le D}`$ 左乘。得到的列系数为 $`M_D(a)`$。这两步都是[同点整映射](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L135-L156)，可先对整数计数操作，再在外部加对数权。模型与实际列在同一个映射下比较。只对实数误差用了 (1)，没有对它用整性。

在 $`a\le D`$ 上，列系数恰为 $`[a=1]`$。故 (1) 直接给出 (2) 第一式。对模型行乘 $`\mu(d)`$ 再求和，(5) 中与 $`d`$ 无关的部分由 [511 式 (3)](511-height-anhinga.md) 消失到任意对数精度，$`-\log d`$ 给出 $`\mathfrak S(v)`$。这里 511 的短和下限可换成任意固定正幂，卷积尾仍有 $`\exp(-c_\epsilon\sqrt H)`$ 的节省。$`B_v(d)-B_v(1)`$ 中整除 $`d`$ 的各项也可略。具体地，$`\ell\le\sqrt D`$ 时提取 $`d=\ell b`$，对 $`(b,v\ell)=1`$ 用同一短和，$`\ell>\sqrt D`$ 时直接用平方分母和 $`\sum_{d\le D}1/\varphi(d)\ll Hh`$。因此

```math
 \sum_{a\ge1}M_D(a)L_a=|I|\mathfrak S(v)+O(nH^{-A}),\qquad
 \sum_{a>D}M_D(a)L_a=O(nH^{-A}).
```

这给出第二式。对尾部 $`a>D`$ 自动有 $`p\le n/D`$，因为 $`y<v-T\le n`$。反过来在 $`p\le n/D`$ 的标记中，$`a=1`$ 不可能，$`1<a\le D`$ 统一被消去。故恢复 511 的原比较方向时无需另估上端边界。

式 (1) 允许看过每行之后选择符号，却对同一行里的列一视同仁。下一步检查在整除表中，非负性、逐列上界以及标记素数之间的交换对称，能否阻止其他列补偿第一列的缺额。

Lean 核验 (3) 的截断、除法与整除、局部系数、短和塌缩和有限收缩。素数分布、模型渐近和整体归约为纸面证明。
