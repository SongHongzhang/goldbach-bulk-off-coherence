# 316 · 同一多项式在两点的对数导数与三坐标高度

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightRow.lean)

[315](315-bit-mellin.md) 把主特征的贡献移到了其他特征，仍需控制其总和。这里回到算术张量几何。只用较小一端的素数，构造一条有理曲线。三个坐标的射影高度给出全圆项，另一端的素性由极点自动选出。中心主弧仍按题面截断。

## 1. 相同的前两个坐标

取充分大偶数 $`n`$，沿用 $`H=\log n,\ h=1+\log H`$。下文 $`w`$ 取 $`n`$ 或 $`n\pm2^j,\ 1\le j\le L`$，$`\Delta`$ 表示中心值减去所有非零移位值的平均。令

```math
 x=n/2-2\sqrt n,\quad
 S=\{q\le x:q\text{ 为奇素数}\},\quad
 F(X)=\prod_{q\in S}(X-q),\qquad
 a(t)=\frac{F'(t)}{F(t)}=\sum_{q\in S}\frac1{t-q}.
```

写 $`b=a(0)`$，$`A_w=(1,b,a(w))`$，$`A_*=(1,b,0)`$。记 $`\mathcal H(A)=\sum_v\log\|A\|_{v,\infty}`$，取所有有限处及实处，各处用坐标最大绝对值，$`|p|_p=p^{-1}`$。乘积公式使之在有理数非零缩放下不变。

把一行看作距离为 1 的两点矩阵。有限处在尺度 1 的局部值就是 $`\log\|A\|_{p,\infty}`$。取绝对值最大的一项除全行，再以局部整变换消去其余项，即得这一公式。参见 [12 月 14 日稿的泛函公理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L135-L191)及[矩阵情形](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L272)。实处取最大范数是这里的高度约定。定长行上改用实欧氏范数只差有界量。

记 $`D_w=\mathcal H(A_w)-\mathcal H(A_*)`$。实处 $`0<a(w)\le |S|/(n/2)<1`$，这一处的差为零。有限处逐一计算得到

```math
 \boxed{D_w=\sum_{\substack{q\in S\\ w-q\ \mathrm{prime}}}\log(w-q)
              +O(\sqrt n H).} \qquad (1)
```

## 2. 极点怎样筛出另一端

所有分母 $`w-q`$ 都是奇数，位于 $`(n/2,n+\sqrt n]`$。

* 对 $`p\le\sqrt{2n}`$，每一项的 $`p`$ 进绝对值至多 $`2n`$。超度量不等式给同一上界，所有这些处合计至多 $`O(\sqrt n H)`$。
* 对 $`\sqrt{2n}<p\le x`$，基准 $`b`$ 只有 $`-1/p`$ 一项的绝对值大于 1，所以 $`|b|_p=p`$。而 $`p^2>2n`$ 使 $`|a(w)|_p\le p`$。增量为零。
* 对 $`p>x`$，基准绝对值至多 1。若 $`p\mid w-q`$，则 $`w-q<3p`$，且商为奇正数，故 $`w-q=p`$。至多一项满足，存在时不能被其余项抵消，增量恰为 $`\log p`$。

也可令 $`B=\prod_{q\in S}q^{\lfloor\log_q(2n)\rfloor}`$。由相同的奇性判断，每个合数分母的所有素因子都在 $`S`$。因此有精确的既约分母公式

```math
 d_w=\mathrm{den}(B a(w))=
          \prod_{\substack{q\in S\\ w-q\ \mathrm{prime}}}(w-q).
 \qquad (2)
```

这里 $`B`$ 与 $`w`$ 无关。进一步，用 $`b'=-\sum_{q\in S}q^{-\lfloor\log_q(2n)\rfloor}`$ 代替两行中的 $`b`$，每个小素数处也有唯一绝对值最大的项，此时 $`D_w=\log d_w`$ 精确成立。保留 $`b`$ 的好处是两次评价共用同一函数。

## 3. 回到原积分

用 [001](001-multiples-of-six.md) 的全圆项 $`R(w)`$ 和主弧项 $`M(w)`$。在每个和数上，把有序配对改为小端在 $`S`$ 内的配对再乘 2。半区分界及大端可能超过 $`n`$ 造成 $`O(\sqrt n+1)`$ 个位置误差。再舍去小端低于 $`n/H^5`$ 的位置，两种计数的对数加权总误差至多 $`O((\sqrt n+n/H^5)H^2)`$。

其余位置上，$`\log q`$ 与 $`H`$ 差 $`O(h)`$。由 [003 第 2 节](003-energy.md) 的上筛，配对数为 $`O(nh/H^2)`$，故一致有

```math
 R(w)=2H D_w+O(nh^2/H).
```

从而保留题面实际主弧及截平，得到

```math
 \boxed{\frac{J(n)}n=
   \frac{2H}n\Delta\mathcal H(A_w)
           -\frac{\Delta M(w)}n+o(1).} \qquad (3)
```

截平损失由 001 控制。高度差也可以换成 $`\Delta\log d_w`$。因此只须在每个充分大偶数上证明

```math
 \Delta\mathcal H(A_w)\ge
 \frac{\Delta M(w)-n(1/1152-\eta)}{2H}
 \qquad (4)
```

其中 $`0<\eta<1/1152`$ 固定。共同的高度基准会消去，所需误差尺度为 $`n/H`$。

## 4. 合并两行会丢失什么

实端的相近性有精确表达。对 $`y=w-q,\ |t|<y`$，

```math
 \frac1{y+t}+\frac1{y-t}-\frac2y
      =\frac{2t^2}{y(y+t)(y-t)} .
```

这决定了 $`\Delta a(w)`$ 的符号，却未控制分母。特别地，任意两个不同和数 $`u,v`$ 对应的外积按列对 $`12,13,23`$ 排列为

```math
 A_u\wedge A_v=(a(v)-a(u))(0,1,b),\qquad
 a(v)-a(u)=(u-v)\sum_{q\in S}\frac1{(u-q)(v-q)} .
```

右端因子不为零。故外积的射影高度与 $`u,v`$ 完全无关。即使只看全部有限处的对数和，扣掉公共项后也只有 $`-\log|a(v)-a(u)|_\infty=O(H)`$，因为实端各项同号且至少有一项。这个损失只针对外积及其总高度，保留单行时 (1) 仍成立。

[HeightRow.lean](../lean/HeightRow.lean) 严格核验七条有限声明，限标准三公理子集。包括一列倒数在无极点和唯一极点时的 $`p`$ 进界、奇数商、基准吸收、外积坐标和两种差分。高度与原题的整体联系是纸面证明。下一步保留各移位的极点重数，检验一条有理函数的差分能否区分中心和其他移位。原题未证。
