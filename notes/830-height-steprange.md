# 830 · 双合数秩在稀疏余类上的两个极值

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepRange.lean)

[827](827-height-stepwidth.md) 的秩把双素数和双合数都计入。加宽邻点试除范围能抵消中心的双合数项，但会把另一些中心的秩差压得过低。下面在同一个模数的全部偶余类上算出这两端，并给出只依赖余类的宽度选择。

## 1. 真表上的两个要求

沿用 827 的二幂区间 $`[X,2X)`$，$`H=\log(4X),h=\log H,k=\log h,t=\log k,L=ht/k`$，$`0\le d,b\le H/8`$。秩差和完整奇异级数的差为

```math
 D=D_{d,b}(n)=\frac{H^2}n(\rho_d(n)-\mathbb A_s\rho_b(n+s))
 -\mathfrak S(n)+\mathbb A_s\mathfrak S(n+s).
```

$`\mathbb A_s`$ 为题定正负二幂步平均。该区间内步集不变。记 $`J(n)`$ 为冻结积分的实部。若逐中心有

```math
 D-J(n)/n\le\varepsilon+o(1),\qquad D\ge-\delta-o(1),
 \qquad \varepsilon+\delta< 1/1152 , \qquad (1)
```

就够了。以下给必要条件，仍须独立控制每个中心。

令 $`Y=\exp(2h(t-2)/k)`$。从 $`W_0=\prod_{p\le Y}p`$ 删去至多两个大于 $`h`$ 的素因子得 $`W`$，选择见下节。写 $`\langle\cdot\rangle_a`$ 为区间内 $`n\equiv a\bmod W`$ 的均值，$`a`$ 只取偶类。记

```math
 C=\prod_{p>2}(1-(p-1)^{-2}),\qquad
 B=2C\sum_{j>1}\frac{f(j)}{|G_j|},
 \qquad \kappa_d=\log\frac{1+2d/H}{1-2d/H},
```

其中 $`j`$ 遍历奇平方自由数，$`f(j)=\prod_{p\mid j}1/(p-2)`$，$`G_j`$ 由模 $`j`$ 的 $`2,-1`$ 生成。收敛性见 [004 第 1 节](004-truncation.md)。

若 $`d\sqrt L/H\to c\ge0`$，$`b/H\to\beta`$，两宽度在整段内固定，置 $`K=\log((1+2\beta)/(1-2\beta))`$。对 $`Z=D`$ 和 $`Z=D-J(n)/n`$ 各有

```math
 \boxed{\begin{aligned}
 \max_a\langle Z\rangle_a&\longrightarrow32e^\gamma c^2-2CK^2,\\\min_a\langle Z\rangle_a&\longrightarrow-(2C+B)K^2 .
 \end{aligned}} \qquad (2)
```

## 2. 固定余类后数单位对

按 [490 第 1 节](490-height-kittiwake.md) 分别以 $`X,X^{2/3}`$ 为基准，像 [742](742-height-treepipit.md) 和 827 那样，若相应的例外导子整除初积则删其一枚大于 $`h`$ 的素因子。删后的 $`W/\varphi(W)\sim 2e^\gamma L`$。设 $`C_W`$ 为 $`C`$ 中仅取整除 $`W`$ 的因子。定义

```math
 R(a)=\frac{W}{\varphi(W)^2}
 \#\{x\bmod W:(x(a-x),W)=1\}
 =2C_W\prod_{\substack{p\mid(a,W)\\ p>2}}\frac{p-1}{p-2}.
```

每个奇素数处有 $`p-2`$ 或 $`p-1`$ 个选择。二处有一个。以下一致于偶类和任一允许步 $`s`$，也包括 $`s=0`$。令 $`P`$ 为奇素数对数权，$`E_d`$ 为 [741](741-height-rockpipit.md) 的双因子权。对 $`A=P,E_d`$ 分别取 $`\lambda=1,\kappa_d`$，则

```math
 \left\langle (A*A)(n+s)/n\right\rangle_a
 =\lambda^2 R(a+s)+o(1). \qquad (3)
```

确实，模 $`W`$ 的每个单位类内，至 $`3X`$ 的前缀由 742 第 2 节和 827 第 3 节给出密度 $`g/\varphi(W)`$，误差 $`O(Xe^{-c_0\sqrt H})`$。这里 $`g=1`$ 或 $`g=g_d`$。后者两因子都超过 $`X^{1/3}`$，旧证明的前缀上限从 $`2X`$ 放至 $`3X`$ 仍在其素数定理范围。非单位素数每个和数至多损失 $`O(H^2\log W)`$，除以 $`n`$ 后可略。

在每对允许类上先固定一端，对另一端用 $`X\le x+y-s< 2X`$ 和 $`1/(x+y-s)`$ 分部求和，再交换求和与积分同样代换。合并所有类并除以 $`X/W+O(1)`$，误差中额外的 $`W^{O(1)}H^{O(1)}`$ 可吸收，主项为

```math
 \frac{R(a+s)}X\int_X^{2X}\frac1v
 \int_0^{v+s}g(x)g(v+s-x)\,dx\,dv .
```

除两端各长 $`X/H^3`$ 外，密度是 $`\lambda+O(h/H)`$，其余有界。因 $`R\ll L`$ 且 $`|s|\ll\sqrt X`$，得到 (3)。

## 3. 不能把题定主弧直接换成完整级数

先有 $`\langle|\mathfrak S(n+s)-R(a+s)|\rangle_a=o(1)`$。确实，乘积中未列的素数引起的差至多

```math
 O(h)\left(\sum_{p\nmid W,\ p>2}p^{-2}
 +\sum_{p\mid n+s,\ p\nmid W}\frac1p\right).
```

这是逐因子比较，完整和部分乘积都为 $`O(h)`$，也可先比较对数。第二和中各素数出现的比例至多 $`1/p+O(W/X)`$。合计 $`O(h/Y+1/h+h^2 W/X)=o(1)`$，其中 $`1/h`$ 支付删去的至多两枚素数。

再用 742 式 (2) 的证明。对 $`T_n=\mathfrak S(n)-\mathbb A_s\mathfrak S(n+s)-M_n/n`$，有 $`\langle |T_n|\rangle_a=o(1)`$。因为中心截尾中整除 $`W_0`$ 的平方自由除数可直接放大至初积的所有除数，用 [044 第 4 节](044-prime-tail.md) 参数二的指数矩估计。其余只须付 $`O(h)\sum_{p\mid n,\ p>Y}1/(p-1)`$，上段计数仍适用。这里 $`M_n`$ 为 [712 第 4 节](712-height-magpiejay.md) 的实际主弧。

现在由 712 式 (2) 和 (3) 得 $`\langle J(n)/n\rangle_a=o(1)`$。秩的换权沿用 827 第 2 节，对两宽度全范围均成立。故对两种 $`Z`$ 都有

```math
 \boxed{\langle Z\rangle_a=
 \kappa_d^2 R(a)-\kappa_b^2\mathbb A_s R(a+s)+o(1).} \qquad (4)
```

误差对宽度一致，允许按余类选择。

## 4. 两个极值和可调的宽度

取 $`a=0`$。中心取到最大值 $`W/\varphi(W)`$，而所有步在奇素数处可逆，故移位平均取到最小值 $`2C_W`$。用 $`\kappa_d\sim4d/H`$（零时直接取零）即得 (2) 的上端。

反向取 $`a\equiv1\bmod W/2`$ 的偶类，中心取到最小值 $`2C_W`$。把移位乘积展开为 $`j\mid W/2`$ 的和，出现频率与 $`[a\bmod j\in G_j]/|G_j|`$ 相差 $`O(1/H)`$，见 004。全部系数和为 $`O(L)`$，故总误差趋零。所选余类同时使所有指示为一。每个固定奇平方自由数最终都整除 $`W/2`$，由收敛性知最大移位平均趋于 $`2C+B`$。这里是渐近取到最大值，足以给出 (2) 的下端。

于是若使用整段固定的两宽度，(1) 必须满足

```math
 32e^\gamma c^2\le\varepsilon+2CK^2,\qquad
 (2C+B)K^2\le\delta,\qquad
 32e^\gamma c^2\le\varepsilon+\frac{2C\delta}{2C+B}
 \le\varepsilon+\frac{2\delta}3 .
```

末步用模三一项给出的 $`B\ge C`$。这些约束对逐中心估计只给必要性。

若允许按余类调节邻点宽度，则当 $`32e^\gamma c^2< 2C\log^2(5/3)`$ 时，可预取

```math
 \kappa_{b(a)}^2=
 \frac{\kappa_d^2R(a)}{\mathbb A_s R(a+s)} .
```

分母至少 $`2C_W`$，右边最终小于 $`\log^2(5/3)`$，故在允许区间唯一可解。这样两种余类均值都一致趋零。仅知道全段的 [740](740-height-carrioncrow.md) 例外数，不能推出每个稀疏余类里的结论，因为一整个余类都可能落入其允许的例外数内。

**核验和下一步。** 以上为纸面证明。Lean 辅助核验单位对因子、两端比较、常数和费用合并。有限实验在模 6、30、210、2310 的 1,278 个偶类核单位对数及宽度反解，完整周期作 6,390 次极值比较，另核 900 个双因子卷积的移位分组。下一步把余类均值升级为每一类内的例外集估计。仍需处理单个例外中心。
