# 816 · 扣除短分母近似后，窗口卷积在均方中恢复输入

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightOneFold.lean)

[815](815-height-bandinput.md) 把短分母校正放到了第一端，第二端可以任取。这里保留这种不对称性。第一端的非零倍数项可由进程平均消去。最后的秩差仍看得到哪些位置恰好与真素数配对。

## 1. 单端恢复式

沿用 815 的 $`a,p,p^*,f`$，固定 $`A=18`$，即 $`X=H^{18}`$。写 $`u=a-p`$，在 $`[0,n]`$ 外延拓为零。窗口仍为 $`Y< q\le Y+W`$，$`Y=n/K`$，$`K\asymp H^2`$，$`W=Y/H^2`$。取 [812](812-height-wavethin.md) 的核

```math
 U=\sum_q q\varphi(q)\asymp WY^2,\qquad
 K_0(z)=\frac1U\sum_q q c_q(z).
```

对每个充分大的偶数有

```math
 \boxed{\left(\frac1n\sum_{|t|\le3n}
 |(K_0*u)(t)-u(t)|^2\right)^{1/2}\ll H^{-8}.} \qquad (1)
```

这是整数线上按位置的均方。误差不依赖第二张表。特别是允许在看到第一端之后再选所有位置的有界权。没有声称每个位置的误差都这么小。

## 2. 第一端在短进程上的消去

由 815 第 3 节的短除数矩界，$`\sum |u(x)|^2\ll n`$。对任意固定 $`N>0`$、$`1\le l\le X`$、任意余类 $`t`$ 和区间 $`J`$，有

```math
 \sum_{\substack{x\in J\\x\equiv t\bmod l}}u(x)\ll_N nH^{-N}. \qquad (2)
```

只需看 $`J\cap[\sqrt n,n]`$，小端和标记的代价 $`O(\sqrt n)`$。由 [814 第 2 节](814-height-arcband.md) 的 Siegel–Walfisz 定理，真表一项的主项为

```math
 \frac{105[(t,l)=1]}{\varphi(l)}\int_{J\cap[\sqrt n,n]}\frac{dx}{\log x}.
```

对 $`p`$ 中的 $`c_d(x)`$，沿 $`t+lj`$ 取完整周期平均，每个本原字符在 $`d\mid l`$ 时不变，否则和为零。所以周期均值为 $`[d\mid l]c_d(t)`$。截段的两端总误差 $`O(d^2)`$，乘 $`1/\log x`$ 用分部求和即可。全部都是对数幂损失。因 $`l\le X`$，所有需要的因子都在截断内，故相同主项由下式给出，

```math
 \sum_{d\mid l}\frac{\mu(d)c_d(t)}{\varphi(d)}
 =\prod_{\ell\mid l,\ \ell\ {\rm prime}}
 \left(1-\frac{c_\ell(t)}{\ell-1}\right)
 =\frac l{\varphi(l)}[(t,l)=1].
```

这就证明 (2)。特别是对分母至多 $`X`$ 的每个有理频率，$`u`$ 的未归一指数和也是 $`O_N(nH^{-N})`$，只需先把 (2) 的指数增大。

## 3. 先反演，再把整块补齐

任取支撑在 $`[-3n,3n]`$ 的实表 $`g`$，$`\sum |g|^2\le n`$。写

```math
 E_r=\frac1r\sum_{x,t}u(x)g(t)c_r(x-t),\qquad
 F_d=\sum_{x\equiv t\bmod d}u(x)g(t)
 =\sum_{r\mid d}\frac rd E_r.
```

最后一个求和中的 $`x,t`$ 都在各自支撑内。取 $`M=H^{10},\ Z=Y/H^{20}`$，记 $`F_d^{>Z}`$ 为只留 $`r>Z`$ 的部分。定义 $`d\in I_m`$ 表示 $`Y< md\le Y+W`$。按 [753 第 1 节](753-height-rosypipit.md) 反演，但保留实际权重，

```math
 \sum_t g(t)(K_0*u)(t)
 =\frac1U\sum_q q^2 E_q
 =\frac1U\sum_{m\ge1}\frac{\mu(m)}m
 \sum_{d\in I_m}(md)^2 F_d^{>Z}. \qquad (3)
```

确实，固定 $`q=md`$ 与 $`r\mid q`$ 后，$`(r/d)/m=r/q`$，其余系数相加给出 $`\sum_{m\mid q/r}\mu(m)=[r=q]`$。而 $`q>Z`$。

按 [752 第 3 节](752-height-longpipit.md) 的间距估计，在两端分别用大筛不等式，再用 Cauchy，有

```math
 \sum_{B< r\le2B}|E_r|\ll n(n/B+B).
```

这里只用支撑长度 $`O(n)`$、平方和 $`O(n)`$ 和最简分数间距。对每个 $`m,r`$，$`\sum_{d\in I_m,\ r\mid d}r/d\ll1`$，因为商位于同一个二倍区间。由此控制三项误差。

- 当 $`m>M`$ 时只含 $`Z< r\le 2Y/m`$。因 $`Z\gg\sqrt n`$，按倍区相加，内层去掉权重后绝对和 $`\ll nY/m`$。归一总尾 $`\ll nY/(WM)=O(nH^{-8})`$。
- 当 $`m\le M`$ 时补回 $`X< r\le Z`$，归一代价至多 $`O(n(n/X+Z)\log(2M)/W)=o(nH^{-8})`$。
- 补回 $`r\le X`$ 用 (2) 的指数和界与 $`\sum|g|\ll n`$。每个 $`E_r\ll_N n^2H^{-N}`$，乘 $`O(X\log(2M)/W)`$ 后也足够。

所以 (3) 可只取 $`m\le M`$ 且直接用 $`F_d`$，误差 $`O(nH^{-8})`$。

## 4. 只有零倍数留下

在补齐的整块中固定 $`m,t`$，写 $`x=t+ld`$，则 $`|l|\le4Km< X`$。对每个 $`l\ne0`$，所有 $`d\in I_m`$ 对应一个模 $`|l|`$ 的进程截段。权重 $`(md)^2`$ 的上界与总变差都是 $`O(Y^2)`$。故由 (2) 分部求和，内和至多 $`O_N(Y^2 nH^{-N})`$。这时还未对 $`t`$ 取绝对值和。乘上 $`\sum |g|\ll n`$、对 $`m,l`$ 求和并除以 $`U`$，总量至多 $`O_N(n^2KM H^{-N}/W)`$，可取 $`N=40`$。

余下 $`l=0`$ 给出 $`c_M\sum_t g(t)u(t)`$，其中

```math
 c_M=\frac1U\sum_{m\le M}\frac{\mu(m)}m
 \sum_{d\in I_m}(md)^2 .
```

将 $`m`$ 补到全部正整数，系数恰为一，因为 $`\sum_{m\mid q}\mu(m)/m=\varphi(q)/q`$。补尾代价至多

```math
 \ll\frac1W\sum_{M< m\le 2Y}\frac1m(W/m+1)
 \ll 1/M+\log(2Y)/W .
```

于是相差 $`O(nH^{-8})`$ 的结论对全部允许的 $`g`$ 一致成立。若 (1) 中差向量非零，取同向的 $`g`$ 使其二范数为 $`\sqrt n`$，得到 (1)。

## 5. 对整数投影的含义

记 $`s_i=2^i`$，$`z=n-y`$，令

```math
 T(y)=\frac1{2L}\sum_{1\le i< L}\sum_{\epsilon=\pm1}
 \left(u(z)+u(z+2\epsilon s_i)-2u(z+\epsilon s_i)\right),
 \qquad \lambda_n=\frac{HLU}D\asymp\frac{H^2}n.
```

对所有 $`g\in[0,140]^{n+1}`$，同一清单给出

```math
 \boxed{\widetilde{\mathcal A}(f,g)
 =\lambda_n\sum_y g_y T(y)+O(H^{-3}).} \qquad (4)
```

确实，按 815 第 3–4 节，$`f`$ 换回 $`u`$ 的步差星号误差为 $`O(H^{-7})`$，故从秩差到 $`\mathcal A(u,g)`$ 总误差 $`O(H^{-3})`$。按 812 第 2 节的核式作双线性展开，所得正是 (4) 中把 $`u`$ 换成 $`K_0*u`$ 的版本。每个平移反射只访问 $`[-3n,3n]`$ 中互异位置。对单步单符号用 (1) 和 Cauchy，再取平均，误差 $`O(\lambda_n n H^{-8})`$。

两个推论值得区分。

- $`g=a`$ 时，由 815 式 (1) 两式的右端相同，$`\widetilde{\mathcal A}(f)=\lambda_n\sum_y a_yT(y)+O(H^{-3})`$。所以只需证明

```math
 \boxed{\text{待证}\qquad \lambda_n\sum_y a_yT(y)\ge -1/4608.} \qquad (5)
```

- 对任意两张允许表 $`g,g'`$，由 815 的高矩截幅估计，(4) 中可用 $`a-p^*`$ 替换 $`u`$，误差仍在原范围。因 $`|a-p^*|\le141`$，得到

```math
 |\widetilde{\mathcal A}(f,g)-\widetilde{\mathcal A}(f,g')|
 \le 564\lambda_n\sum_y|g_y-g'_y|+O(H^{-3}).
```

因此第二端改动 $`o(n/H^2)`$ 个位置不影响极限读数。这里第一端一直是校正表 $`f`$。[813](813-height-arcmix.md) 同时改了两端，且未扣除短分母近似，两种结论可以同时成立。

**核验与边界。** 一般推导为纸面证明。Lean 辅助核验局部因子、权重、同余、对偶、稀疏改值与阈值传递。有限实验核 19,840 个字符周期均值、496 个局部密度与 976 次带截断的完整核反演。尚未控制 (5) 中由真素数本身选中的位置。下一步检验，若利用二幂步差的局部结构，哪些位置仍可在第二端同时出现，能否将所需的有向界限制到更小的集合。
