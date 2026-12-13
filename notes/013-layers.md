# 013 · 每个偶数上的二因子与三因子计数

2026-12-14 · [题面](../README.md) · [平方筛](011-square.md) · [尾界](012-tails.md) · [整数下和](../scripts/mass23.py) · [Lean](../lean/Layers.lean)

## 1. 一条无条件的下界

取充分大的偶数 $`n`$，记 $`H=\log n`$，$`h=\log H`$，$`I=(\sqrt n,n]\cap\mathbb Z`$。把 $`I`$ 中恰好由 $`j`$ 个**不同**素数相乘得到、且每个素因子都大于 $`n^{1/10}`$ 的数记成集合 $`E_j`$。对偶数 $`|m-n|\le\sqrt n`$，数有序对

```math
N_{2,23}(m)=\#\{(x,y)\in E_2\times(E_2\cup E_3):
       x+y=m,\ (x,y)=1\}.
```

以下纸面证明给出

```math
\boxed{H^2N_{2,23}(m)\ \ge\ R(m)+\frac14 n\mathfrak S(m)}.
```

这里 $`R(m)`$ 仍按原题的素数区间和对数权计算，$`n`$ 固定，$`\mathfrak S(m)=2\prod_{p>2}(1-(p-1)^{-2})\prod_{p\mid m,\ p>2}(p-1)/(p-2)`$。特别地，丢掉 $`R(m)\ge0`$ 也能得到这一小类合数对的正比例下界。证明保留 $`R(m)`$ 的原因是，按原题的二次幂移位取平均后可得

```math
AR\le H^2 A N_{2,23}-\tfrac14 n A\mathfrak S.
```

方向很重要。对中心使用同一不等式，只能给 $`R(n)`$ 上界。原题所需的下界仍缺。

## 2. 两个补集相乘

设 $`P`$ 是 $`I`$ 上的素数指示函数。选一个非负筛权 $`V`$，在 $`P=1`$ 时等于 1。另取 $`0\le U_j\le\mathbf1_{E_j}`$，使

```math
P+U_2+U_3\le V.
```

用星号表示加法卷积。直接展开 $`(V-U_2)*(V-U_2-U_3)\ge P*P`$，用交换律得到

```math
U_2*(U_2+U_3)\ \ge\ P*P+V*(2U_2+U_3)-V*V.
```

左端去掉不互素对只损失 $`O(n^{9/10})`$，因为公共素数整除 $`m`$ 且超过 $`n^{1/10}`$，这样的素数个数有绝对上界。又有 $`H^2(P*P)(m)\ge R(m)-2\sqrt n H^2`$。所以只需让两个混合项之和比 $`V*V`$ 多出足够的量。所需的三个卷积都至少有一端能展开成短除数和。

## 3. 改变平方内的系数

沿用 [011 第 2、3 节](011-square.md) 的 $`Y=H^{100}`$，$`W=\prod_{p\le Y}p`$，$`Z=W/\varphi(W)`$，$`\psi_p(x)=(1-p\mathbf1_{p\mid x})/(p-1)`$。这次取

```math
\alpha=\frac{2499}{10000},\quad D=n^\alpha,\quad
\kappa=\frac25,\quad c(t)=1+\kappa-2\kappa t,\quad
t_d=\frac{\log d}{\log D}.
```

对函数 $`b`$ 写 $`G_b=\sum_{d\le D,\ (d,W)=1}\mu^2(d)b(t_d)/\varphi(d)`$。取

```math
T(x)=\frac1{G_c}\sum_{d\le D,\ (d,W)=1}
  \mu^2(d)c(t_d)\prod_{p\mid d}\psi_p(x),\qquad
V(x)=\mathbf1_{x\in I,\ (x,W)=1}T(x)^2 .
```

素数端满足所需归一化。由 011 的调和和估计及分部求和，$`b=c,c^2`$ 时

```math
G_b=\frac{\log D}Z\int_0^1 b(t)\,dt+O(h^2).
```

在独立整除模型中，正交性给出

```math
\frac{H}{Z}\mathbb E T^2
=\frac{H G_{c^2}}{Z G_c^2}=a+o(1),\qquad
a=\frac{1+\kappa^2/3}{\alpha}=\frac{31600}{7497}.
```

这里 $`\int c=1`$。在 $`T=\sum_{e\mid x}\lambda_e`$ 中，$`e\le D`$ 平方自由，$`(e,W)=1`$，且

```math
\lambda_e=\frac{\mu(e)e}{\varphi(e)G_c}
 \sum_{b\le D/e,\ (b,eW)=1}
 \frac{\mu^2(b)c(t_e+t_b)}{\varphi(b)}.
```

由于 $`c`$ 正且递减，$`|\lambda_e|\le e/\varphi(e)\le2`$，故平方后的系数仍至多为 $`4\cdot3^{\omega(l)}`$，$`l\le D^2`$。于是 011 第 3.1、3.2 节的短容斥和逐素数密度替换原样适用。取整代价 $`D^4\exp(O(h^2))=n^{0.9996+o(1)}`$，两端同时含有同一大素数产生的密度误差为 $`O(H^7/Y)`$。因而一致有

```math
\frac{H^2(V*V)(m)}{n\mathfrak S(m)}=a^2+o(1).
```

## 4. 两种合数在筛中各占多少

固定 $`0<\lambda<1/2`$，只在 $`\lambda n< x\le(1-\lambda)n`$ 上选 $`U_j`$，这也确保 $`m-x\in I`$。对 $`x\in E_2\cup E_3`$，代入上式计算 $`\lambda_e`$，限制 $`(b,e)=1`$ 删去的和至多 $`O(G_c n^{-1/10})`$。由分部求和，对于 $`e\mid x`$，

```math
\lambda_e=\mu(e)g(\log e/H)+o(1),\qquad
g(v)=(1-v/\alpha)_+(1-\kappa v/\alpha).
```

这里给 $`e>D`$ 补零，用到 $`\int_{v/\alpha}^1 c(t)\,dt=g(v)`$ 对 $`0\le v\le\alpha`$ 成立。项数至多 8，误差一致。最大素因子至少为 $`(\lambda n)^{1/3}>D`$。按素因子从小到大，以 $`s,t`$ 表示前两个的对数除以 $`H`$，得到

```math
T(x)=
\begin{cases}
L_2(s)+o(1),&x\in E_2,\\ L_3(s,t)+o(1),&x\in E_3,
\end{cases}
```

```math
L_2(s)=1-g(s),\qquad L_3(s,t)=1-g(s)-g(t)+g(s+t).
```

$`g`$ 非负、递减、凸，且 $`g(0)=1`$。故 $`L_j`$ 在非负象限上取值于 $`[0,1]`$，且每一坐标都单调不减。例如 $`g(s)-g(s+t)`$ 随 $`s`$ 递减。定义

```math
b_2=\int_{1/10}^{1/2}\frac{L_2(s)^2}{s(1-s)}\,ds,\qquad
b_3=\iint_{\substack{1/10< s< t\\s+2t<1}}
   \frac{L_3(s,t)^2}{st(1-s-t)}\,ds\,dt.
```

将两个开区域各自用有限多个不重叠的小区间或矩形从内部逼近，闭包严格落在区域内。在一个小格中，令 $`U_j`$ 为左下角的 $`L_j^2`$ 减去固定 $`\varepsilon>0`$ 后取正部，格外取零。对足够大的 $`n`$，第 2 节的逐点条件成立。给定小格 $`B`$，满足条件的 $`x`$ 数目为

```math
(1-2\lambda)\frac nH \left(\int_B d\nu_j+o(1)\right),
\quad d\nu_2=\frac{ds}{s(1-s)},\quad d\nu_3=\frac{ds\,dt}{st(1-s-t)}.
```

确实，固定较小素因子的乘积 $`r`$，用素数定理数 $`(\lambda n/r,(1-\lambda)n/r]`$ 中的最大素数。由于小格离斜边有正距离，它比所有已取因子都大，且在与它们不交的固定指数区间内。对其余素因子用 $`\sum_{n^u< p\le n^v}1/p=\log(v/u)+o(1)`$ 分部求和，得到上式。素因子已排序，无须阶乘。

## 5. 混合项所需的分布估计

先固定第 4 节的一个小格，令 $`f`$ 为对应整数的指示函数。记 $`E(q)`$ 为在既约类 $`b\bmod q`$ 上取最大值的误差

```math
\left|\sum_{x\equiv b\bmod q}f(x)-
\frac1{\varphi(q)}\sum_{(x,q)=1}f(x)\right|.
```

对任意固定 $`A,\delta>0`$，有

```math
\sum_{q\le Q} E(q)\ll_{A,\delta}n H^{-A},\qquad Q=n^{1/2-\delta}.
```

常数也允许依赖固定小格及 $`\lambda`$。这里给出证明，以核对端点和模数。

1. 每个素数变量原本位于互不相交的区间内，另有乘积的上下界。用公比 $`1+H^{-K}`$ 的网格分割这些区间，末段截短。与乘积边界相交的小盒只产生落在两个总长度 $`O(n H^{-K})`$ 的区间内的整数，且无重数。对每个模数用长度除以 $`q`$ 加一，主项用长度除以 $`\varphi(q)`$。总损失 $`O(n H^{1-K}+Q)`$，取 $`K>A+3`$。其余小盒的个数至多 $`O(H^{3K+3})`$。
2. 在一个完全落入的小盒中，写 $`x=rs`$，$`r`$ 是最小素数，$`s`$ 是其余素数之积。两列系数绝对值均至多 1，长度尺度 $`R_0,S_0\gg n^{1/10}`$，$`R_0S_0\asymp n`$。用特征正交性去掉主特征。对其余特征写模数 $`q=dk`$，其中 $`d>1`$ 为导子。把 $`(r,k)=(s,k)=1`$ 放入两列系数，则只需对模 $`d`$ 的本原特征估计两和乘积的绝对值，权重至多 $`1/(\varphi(d)\varphi(k))`$。
3. 对 $`d\le H^C`$，由 [Siegel–Walfisz 定理 7.2](https://ocw.mit.edu/courses/18-156-projection-theory-spring-2025/mit18_156_s25_lec07.pdf#page=1)，在 $`r`$ 的两个端点取差，再对模 $`d`$ 的单位类求和，得到 $`O_B(R_0 H^{-B})`$，$`B`$ 可任意大。排除整除 $`k`$ 的素数至多损失 $`O(H)`$，可吸收。另一列用平凡界，对 $`d,k`$ 求和所得 $`O_B(n H^{C+1-B})`$。
4. 对 $`D_0< d\le2D_0`$，$`D_0\ge H^C`$，固定 $`k`$，用 Cauchy 和[乘法大筛 §14.1](https://people.math.harvard.edu/~landesman/assets/analytic-number-theory-notes.pdf#page=89)。两列各以 $`d/\varphi(d)`$ 作权，合计至多为常数乘

```math
\frac{\sqrt{(R_0+D_0^2)(S_0+D_0^2)R_0S_0}}{D_0\varphi(k)}
\ll\frac1{\varphi(k)}
\left(\frac n{D_0}+\frac n{\sqrt{R_0}}+\frac n{\sqrt{S_0}}+D_0\sqrt n\right).
```

这里可放宽导子求和范围，因为已取绝对值。用 $`\sum_{k\le Q}1/\varphi(k)\ll H`$，再加总至多 $`O(H)`$ 段。先按 $`A,K`$ 取足够大的 $`C`$，再取 $`B`$，足以抵消所有小盒。由此得证。

取 $`\delta=1/10000`$。对 $`V(m-x)`$ 作 [011 第 3.1 节](011-square.md) 的奇偶两阶容斥，展开后的模数 $`q\le D^2\exp(O(h^2))\le Q`$，系数绝对值 $`\le4\cdot3^{\omega(q)}`$。$`E(q)\ll nh/q`$，故同 011 第 3.3 节，用 Cauchy 和 $`\sum_{q\le Q}9^{\omega(q)}/q\ll H^9`$，带系数的误差仍可小于任意指定的对数负幂乘 $`n`$。

还须处理两种非互素情形。

- 若 $`(q,m)>1`$，实际有贡献的 $`x`$ 必有一个 $`p\mid m`$ 也整除 $`x`$，于是 $`p>n^{1/10}`$。这样的 $`x`$ 只有 $`O(n^{9/10})`$ 个，每个 $`m-x>0`$ 上的除数系数绝对值之和为 $`n^{o(1)}`$。这里用 $`\sum_{d\mid r}3^{\omega(d)}\le\tau(r)^3`$ 和初等除数界。
- 在单位类主项中把 $`\sum_{(x,q)=1} f(x)`$ 换成 $`\sum_x f(x)`$，单个模数的计数损失至多 $`n\sum_{p\mid q,\ p>n^{1/10}}1/p\ll n^{9/10}`$。用 $`\sum_{q\le Q}3^{\omega(q)}/\varphi(q)\ll H^4`$ 即可。

余下的主项在每个大素数处将 $`\mathbf1_{p\nmid m}/(p-1)`$ 换成 $`1/p`$，代价同 011 第 3.3 节。小素数存活率为 $`S_W(m)/Z`$，$`S_W(m)=\mathfrak S(m)(1+O(H/Y))`$。大素数侧取独立均值 $`G_{c^2}/G_c^2`$。因此每个固定小格满足

```math
\frac{H^2(f*V)(m)}{n\mathfrak S(m)}
   =a\frac Hn\sum_x f(x)+o(1).
```

## 6. 严格余量

按格取线性组合，代回第 2 节，先取 $`n`$ 的下极限，再取小格逼近积分、$`\varepsilon,\lambda`$ 趋零，得到

```math
\liminf_{\substack{n\to\infty\\2\mid n}}
\ \min_{\substack{2\mid m\\|m-n|\le\sqrt n}}
\frac{H^2N_{2,23}(m)-R(m)}{n\mathfrak S(m)}
\ \ge\ a(2b_2+b_3-a).
```

为了核对严格不等式，[脚本](../scripts/mass23.py) 只用整数和有理数。取 $`M=4000`$，一维小格的左端点为 $`i/M`$，二维左下角为 $`(i/M,j/M)`$。用 $`L_j`$ 的单调性，分子取左端值的平方，分母分别用以下上界

```math
\frac{(i+1)(M-i)}{M^2},\qquad
\frac{(i+1)(j+1)(M-i-j)}{M^3}.
```

二维只取 $`i\ge M/10`$，$`j\ge i+1`$，$`i+1+2(j+1)\le M`$ 的格，共 652400 格。这里直接估计积分，边界零测。每格乘上面积及 $`10^{15}`$ 再向下取整。结果为

```math
b_2\ge\frac{1724540711350958}{10^{15}}>1.723,\qquad
b_3\ge\frac{833594796661308}{10^{15}}>0.832.
```

即使只用最后的三位小数下界，也有 $`a(2b_2+b_3-a)>1/4`$。这就证明了第 1 节的断言。

## 核验范围及下一步

可运行

```sh
python -B scripts/mass23.py
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/Layers.lean
```

[Layers.lean](../lean/Layers.lean) 在 Lean 4.36.0、同 009 的 Mathlib 下通过，仅标准三公理。`BOC.Layers` 中的 ramp_anti、g_anti、drop、triple_mono、triple_bounds 用 $`s/\alpha,t/\alpha`$ 坐标核验单调性和范围，complement 核验逐点补集不等式，margin 以两个小数下界为假设核验严格余量。格点运算由独立脚本执行。极限、积分估计及算术分布部分为纸面证明，未形式化。

如果将右边也只限于 $`E_2`$，上述余量变为 $`a(2b_2-a)`$。下一步要检验，更换平方内的系数能否使它为正，并找出这个问题与素数对下界的联系。
