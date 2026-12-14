# 181 · 有上限的素数列需要多长的单端测试

2026-12-15 · [题面](../README.md) · [上篇](180-cap-test.md) · [Lean](../lean/CapSwap.lean)

[180](180-cap-test.md) 把比较列的素数权限制在 $`[0,\log n+2]`$。本篇确定一个方向上的尺度。若要由单端剩余类测试保证比较列的中心配对不会下降固定量，模数上限的**对数**须超过相应尺度的任意固定倍数。只考虑主弧截尾有界的中心时，这个尺度会变小。

## 1. 两种尺度

沿用 180 的 $`a,b,S,I,F_v,B,A_n`$，记 $`\Delta(n)=\mathfrak S(n)-M_n(n)/n`$。在 $`X\le n\le2X`$ 上令

```math
 H=\log X,\quad h=\log H,\quad k=\log h,\quad t=\log k,
 \qquad
 g=\begin{cases}
 h/10 &\text{所有中心},\\[2pt]
 2h(t-2)/k &\text{要求主弧截尾有界}.
 \end{cases}
```

这里的常数用于下界构造。给定模数上限 $`Y`$，把单端误差定义为

```math
 E_Y(b)=
 \sum_{q\le Y}\tau(q)^4
   \max_{u\bmod q}\sup_J
   \left|\sum_{\substack{p\in S\cap J\\p\equiv u\bmod q}}(b_p-a_p)\right| ,
 \qquad (1)
```

其中 $`J`$ 遍历区间。它包括 $`q\mid v-p`$ 的检验，允许任意移位。它直接测试素数端的改动。若只测一个端点是否素数，却把改动乘数放在配对的两端，得到的是另一类测试，见 180 第 4 节。

**足够长时。** 若 $`\log Y/g\to\infty`$ 且 $`E_Y(b)=o(X/H)`$，则相应范围内 $`F_n(a,a)-F_n(b,b)=o(1)`$。取 $`D=\min(\sqrt Y,n^{1/8})`$ 即可用 180 式 (1)、(2)。在全部偶数上用 $`n/\varphi(n)\ll h`$，在 $`\Delta(n)\le C_0`$ 上用 [044 式 (1)](044-prime-tail.md) 的 $`n/\varphi(n)\ll ht/k`$。反向增量直接用 180 的上限列控制。

**固定倍数仍不够。** 令 $`C\ge1`$ 为任意固定常数，取 $`Y=e^{Cg}`$。两种情形各有趋于无穷的尺度和偶数 $`n\in[X,2X]`$，以及满足上限的同一列 $`b`$，使每个固定 $`A>0`$ 均有 $`E_Y(b)\ll_A XH^{-A}`$，但

```math
 F_n(a,a)-F_n(b,b)=\frac{X}{8nC}+o(1),\qquad
 \max_{0<|v-n|\le\sqrt n}|F_v(a,a)-F_v(b,b)|=o(1).
 \qquad (2)
```

第二种情形还能使 $`\Delta(n)=o(1)`$，且对真实权有 $`B(a,a)-M_n(n)/n+A_n\mathfrak S=o(1)`$。此时 $`C=1`$ 的比较列低于所需下界。原题的素数权没有改变，构造只排除用过短的单端测试保证这种稳定性。由比较列下界传回原题用的是 [180 式 (4)](180-cap-test.md) 的另一个方向。

## 2. 选择能同时估计许多模数的尺度

令 $`Q=\exp(H^{1/5})`$，只在本篇的辅助圆法中使用，题面的主弧不变。可取一列 $`X\to\infty`$，使每个 $`l\le Q^2`$、单位类 $`u\bmod l`$ 和 $`X/H^6\le x\le3X`$ 都满足

```math
 \sum_{p\le x,\ p\equiv u\bmod l}\log p
 =\frac x{\varphi(l)}(1+O(Q^{-50})).\qquad (3)
```

证明如下。由 [Landau–Page 定理，见引理 2.1](https://arxiv.org/pdf/1005.4703#page=2)，有绝对常数 $`c>0`$，在导子至多 $`e^j`$ 内，至多一个本原实特征有实零点 $`1-\beta< c/j`$。有任意大的整数 $`j`$，在同样范围内没有 $`1-\beta< c/(2j)`$ 的实零点。否则每个充分大的相邻 $`j,j+1`$ 所给特征按 $`j+1`$ 的唯一性必须相同，固定特征的零点不能趋近 1。

令 $`H=(j/100)^5`$，故 $`Q=e^{j/100}`$。把 $`l`$ 乘以二的幂提升到 $`[Q^{60},2Q^{60})`$。在该模数上实零点距 1 至少为常数除以模数的对数。用 [定量 Linnik 定理 2(i)](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/) 时，$`\log x/\log(Q^{60})\gg H^{4/5}`$，两项相对误差均为 $`O(Q^{-50})`$。去掉素数幂，合并所有单位提升，再补可能漏掉的素数 2，得到 (3)。提升是为压低定理中模数对数平方除以模数的误差。

## 3. 一个端点带同余的素数对

记 $`P(r)=(\log r)\mathbf1_{r\ {\rm prime}}`$，$`J_0=[X/8,X/4]`$。令 $`q\le Y`$。对除至多 $`O(XQ^{-1/4})`$ 个整数以外的 $`n\in[X,2X]`$，下式对所有 $`J\subset J_0`$、$`q`$ 及剩余类 $`u`$ 同时成立

```math
 \sum_{\substack{p\in J,\ r=n-p\\ r\equiv u\bmod q}}\log p\,P(r)
 = |J|\,\frac{q\,\mathbf1_{(u(n-u),q)=1}}{\varphi(q)^2}
   \prod_{\ell\nmid q}\left(1+\frac{c_\ell(n)}{(\ell-1)^2}\right)
    + O_A(XH^{-A}) .\qquad (4)
```

$`p,\ell`$ 只取素数，$`c_d`$ 为 Ramanujan 和。在同一例外集界内，还能要求题面所有 $`v=n,n\pm2^j`$ 均有 $`F_v(a,a)=\mathfrak S(v)+o(1)`$。以下给出误差细节。

### 次弧与区间

用分母 $`d\le Q`$、半宽 $`2Q/X`$ 的辅助主弧。对 $`p`$ 的区间指数和，补集上由 [178 第 4 节](178-pair-mask.md) 的 Vinogradov–Vaughan 估计有上界 $`O(XH^4/\sqrt Q)`$。对 $`r`$ 限制在 $`[X/H^6,3X]`$ 和给定剩余类，指数和的平方积分至多 $`O(XH^2)`$。故次弧卷积系数的平方和为 $`O(X^3H^{10}/Q)`$。

先用步长 $`X\exp(-h^2)`$ 的端点网格。网格区间、模数、剩余类和移位的总数为 $`Q^{o(1)}`$。阈值取 $`X\exp(-h^2)`$，用 Chebyshev 不等式取并集，例外数在预算内。回到任意区间只需对原计数及主项估计端点，损失 $`O(XH^2\exp(-h^2))`$，主项系数至多 $`O(H^2)`$，也可由下文的乘积看出。

### 主弧及局部因子

在 $`a'/d+\beta`$ 上，用 (3) 及分部求和。第一端连续积分的系数为 $`\mu(d)/\varphi(d)`$，第二端为

```math
 \frac1{\varphi([d,q])}\sum_{\substack{b\bmod [d,q]\\ (b,[d,q])=1,\ b\equiv u\bmod q}}e(a'b/d).
```

两端误差均为 $`O(XQ^{-48})`$，因 $`[d,q]\le QY\le Q^2`$，合并余类后分部求和只损失 $`O(Q)`$。弧总长 $`O(Q^3/X)`$。非单位类没有大素数。连续积分的乘积再乘 $`e(-n\beta)`$ 并积分，延伸到整条实线得交叠长度 $`|J|`$，每个积分乘积的尾部为 $`O(X/Q)`$。

具体地，对平方自由 $`d=d_1d_2`$，$`d_1\mid q,\ (d_2,q)=1`$。若 $`(u,q)=1`$，对 $`a'`$ 求和后该分母的因子为

```math
 \frac1{\varphi(q)}
 \frac{\mu(d_1)c_{d_1}(n-u)}{\varphi(d_1)}
 \frac{c_{d_2}(n)}{\varphi(d_2)^2}.
```

设 $`\sigma=1/10`$。上式绝对值乘 $`d^\sigma`$ 后的和至多

```math
 Y^{O(1)}\prod_\ell
 \left(1+\frac{\ell^\sigma |c_\ell(n)|}{(\ell-1)^2}\right)
 \le Y^{O(1)}\exp(O(H^\sigma))=Q^{o(1)} .
```

不整除 $`n`$ 的素数给出收敛乘积。其余将 $`\ell\le H`$ 与 $`\ell>H`$ 分开，前者用整数和，后者用因子个数 $`O(H)`$。因此积分尾部可加总，补足 $`d>Q`$ 的误差也只有 $`O(XQ^{-\sigma+o(1)})`$。对每个 $`\ell\mid q`$ 的局部和为 $`1-c_\ell(n-u)/(\ell-1)`$，相乘即得 (4)。

同一证明对和数 $`v\in[X/2,3X]`$、任意两端子区间也成立，只需将 $`|J|`$ 换成连续交叠长度并在网格中再加入第二个区间。取 $`q=1`$，两端区间都用中心的 $`I`$，交叠长度是 $`n+O(n/H^5)`$。对各固定移位平移例外集再求并即可。

## 4. 用粗数补回各剩余类的质量

令 $`R_Y(r)`$ 为 $`r`$ 没有不超过 $`Y`$ 的素因子的指示函数。定义

```math
 K_n=\prod_{\ell\le Y}\frac{\ell}{\ell-1}
     \prod_{\ell>Y}\left(1+\frac{c_\ell(n)}{(\ell-1)^2}\right).
```

对偶数中心，在 (4) 的同一范围内将 $`P(r)`$ 换成 $`K_n R_Y(r)`$ 后，主项逐类相同。事实上，若 $`(u(n-u),q)>1`$，两边均无贡献。否则

```math
 \sum_{\substack{p\in J,\ r=n-p\\ r\equiv u\bmod q}}
       \log p\, R_Y(r)
 =\frac{|J|}{\varphi(q)}
   \prod_{\substack{\ell\le Y\\\ell\nmid nq}}\left(1-\frac1{\ell-1}\right)
   +O_A(XH^{-A}).
```

为证此式，在 $`m=\lceil h^2\rceil`$ 个素因子处截断容斥。总模数至多 $`qY^m=\exp(O_C(h^3))=Q^{o(1)}`$。每个新增素数不整除 $`nq`$ 时排除一个单位类，整除 $`n`$ 时无须排除。由 (3) 可逐项相加。截断余项用下一层的容斥绝对和界住，主项损失比例至多

```math
 \frac{(\sum_{2< \ell\le Y}1/(\ell-1))^{m+1}}{(m+1)!}
 \ll_A H^{-A}
```

这里比例相对于 $`|J|/\varphi(q)`$。素数 2 已整除 $`n`$。乘回 $`K_n`$ 时，$`\ell\mid q`$ 贡献 $`\ell/(\ell-1)`$，其余小素数由

```math
 \frac\ell{\ell-1}\left(1-\frac1{\ell-1}\right)=1-\frac1{(\ell-1)^2},
 \qquad \frac\ell{\ell-1}=1+\frac1{\ell-1}
```

分别对应 $`\ell\nmid n`$ 和 $`\ell\mid n`$。大素数因子已在 $`K_n`$ 中。由 Mertens 估计 $`K_n\ll_C h^2`$，这点损失可吸收。

## 5. 同时选择中心和权

取 $`y=e^g,\ D_0=\prod_{\ell\le y}\ell`$，只取 $`D_0\mid n`$。两种情形最终都有 $`D_0=Q^{o(1)}`$，所以第 3 节的例外只占这些倍数的趋零比例。又在这批倍数上

```math
 \mathop{\rm avg}_{D_0\mid n}
  \sum_{\substack{\ell\mid n\\\ell>y}}\frac1\ell
 \ll 1/y+hD_0/X=o(1).
```

这是因为每个这样的素数的整除比例是 $`O(1/\ell+D_0/X)`$。从而除去相对密度趋零的一部分后，由 Mertens 公式

```math
 \mathfrak S(n)=(1+o(1))e^\gamma g,\qquad
 K_n=(1+o(1))e^\gamma Cg .
```

第二种情形还可要求 $`|\Delta(n)|\le1/k`$。用 [175 第 4 节](175-rough-mean.md) 的截尾平均，取其中 $`c=2`$。该节只涉及小素数的除数已经放宽至 $`d\mid D_0`$，大素数的整除概率在取完整 $`D_0`$ 时同样成立，所以平均绝对值仍为 $`o(k^{-A})`$。这里不需要该文为等差数列素数定理而删除一个素因子。

在这些好中心上，只对 $`p\in J_0`$ 改权。记 $`r=n-p`$，令

```math
 b_p=a_p+\frac{a_p}{2H K_n}\big(K_n R_Y(r)-P(r)\big).
 \qquad (5)
```

增量至多 $`a_p/(2H)\le1/2`$，减量比例至多 $`(1+o(1))/(2K_n)`$，所以确实满足上限及非负性。给定 $`p`$ 的剩余类等价于给定 $`r`$ 的剩余类。第 3 和第 4 节主项相等，故 (1) 中每项都有任意固定对数精度。总权 $`\sum_{q\le Y}\tau(q)^4\ll YH^{O(1)}`$ 也只损失固定对数幂。

在中心，$`r`$ 若为素数，则 $`R_Y(r)=1`$，$`P(r)=H+O(1)`$，改动使该项相对下降 $`(1+o(1))/(2K_n)`$。两端不可能同时改动。用 (4) 的 $`q=1,\ J=J_0`$，算上交换次序，

```math
 F_n(a,a)-F_n(b,b)
 =(1+o(1))\frac2{2K_n}\frac{X}{8n}\mathfrak S(n)
 =\frac{X}{8nC}+o(1).
```

在任一非中心 $`v`$，上调部分每个配对至多多出 $`O(H)`$，二元筛给出总影响 $`O(h/H)`$。下调部分要求 $`p,n-p,v-p`$ 同为素数，三者均远大于 $`n^{1/40}`$。由 [177 第 2 节](177-half-mask.md) 的三禁类计数，取小素数段一直到 $`n^{1/40}`$，有 $`O(Xh^3/H^3)`$ 个，故影响 $`O(h^3/H)`$。这给出 (2)。

最后在第二种情形，用第 3 节对所有题面移位的结论及 $`\Delta(n)=o(1)`$，

```math
 B(b,b)-M_n(n)/n+A_n\mathfrak S=-\frac{X}{8nC}+o(1).
```

因 $`X/(8n)\ge1/16`$，在 $`C=1`$ 时这足以使比较下界失败。这还不能控制第 3 节的例外中心或未选尺度的所有偶数。

## 核验范围

[CapSwap.lean](../lean/CapSwap.lean) 中 `localFree`、`localHit`、`localFixed`、`balance`、`cap`、`drop` 已在 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 上严格通过，仅用标准三公理范围内的公理。它们检验局部因子、加权和相减、上限和单对降幅。选取尺度、圆法、筛估计和渐近结论是纸面证明。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/CapSwap.lean
```
