# 621 · 短素数容量逐行上界，取整按各行长度支付

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightWaxbill.lean)

沿用 [620](620-height-honeyeater.md) 的 $`\alpha=0.013,\ \beta=0.487,\ T=X^{0.513}`$。任取偶数 $`X/3\le v\le3X`$。对素数 $`z< r\le z^{3/2}`$ 定义

```math
 \mathcal U=\{1< u\le3X^\beta:R_{X^\alpha}(u)=1\},\qquad
 M_{u,r}(v)=\sum_{\substack{up+rq=v\\ p>T,\ q>Y}}\log p ,
```

其中 $`p,q`$ 为素数。按 [587](587-height-turaco.md)，合数 $`up`$ 上的唯一大因子是 $`p`$，而 $`rq`$ 也唯一分解。故 620 第 2 节的 $`M(s)`$ 恰是这些行对 $`u\in\mathcal U,\ r\le z^s`$ 的和。这里没有删去短端，也没有代入真实配对权。

**纸面定理。** 写 $`t_u=\log u/H`$。在上述全部范围一致有

```math
 \boxed{M_{u,r}(v)\le
 (8+o(1))\frac{v\mathfrak S(v)}{H ur(1-t_u)}
 [\gcd(ur,v)=1].} \qquad (1)
```

因此可在两指标上加任意非负权。特别地，记 $`a_1`$ 为 620 开头的 $`a`$ 在各层积分内插入 $`(1-\sum t_i)^{-1}`$ 后所得的常数。则

```math
 M(s)\le(8a_1+o(1))\frac{v\mathfrak S(v)}H
 \sum_{\substack{z< r\le z^s\\ r\nmid v}}\frac1r .
```

620 第 1 节的分盒极限可乘这个连续有界因子，$`a_1\le a/0.513`$。保留素数和使空区间的上界也为零。将它换成 $`\log s+O_A(H^{-A})`$ 对 $`1\le s\le3/2`$ 一致成立，由素数定理分部求和及 $`\log z=H^{1/3}/h^2`$ 即得。

## 1. 退化行与筛长

有 $`(u,r)=1`$。若 $`r\mid v`$ 则 $`r\mid p`$，若某素数整除 $`(u,v)`$ 则它整除 $`q`$。因 $`p,q>\max(u,r)`$，这些行全空。其余行写作

```math
 p=p_0+rj,\quad q=q_0-uj,\qquad
 N=v/(ur),\quad D=\sqrt N H^{-5}.
```

两个正值要求把 $`j`$ 限在长度 $`N`$ 的区间。$`X^{0.513-o(1)}\le N\le 3X^{0.987}`$，故 $`D< Y`$。对每个素数 $`l`$，积为零的根数 $`\rho_l`$ 在 $`l\mid urv`$ 时为一，否则为二。前者或者有一式为非零常数，或者两根重合。特别地 $`\rho_2=1`$。

用 [568 第 3 节](568-height-barbthroat.md) 的平方权，禁根率取 $`\rho_l/l`$。其反演只用乘性和各率小于一。置

```math
 G(D)=\sum_{d\le D}\mu^2(d)\prod_{l\mid d}\frac{\rho_l}{l-\rho_l}.
```

每对素数的平方权为一，计数上界为

```math
 N/G(D)+O\left(\sum_{d,e\le D}2^{\omega([d,e])}\right)
 =N/G(D)+O(NH^{-8}).
```

这里 $`\omega`$ 数不同素因子，筛系数模至多一，取整用 $`2^{\omega([d,e])}\le\tau(d)\tau(e)`$。误差相对于每一行都足够小。

## 2. 一致保留奇异级数

先设奇素数全有两根，所得和记作 $`G_0`$。其系数是 $`\tau(d)/d`$ 与一个绝对可和的乘性函数的 Dirichlet 卷积。后者在 $`l`$ 的生成式为

```math
 (1+g_l x)(1-x/l)^2,\qquad g_2=1,\qquad g_l=2/(l-2)\ (l>2).
```

奇素数处非常数项绝对值之和为 $`O(l^{-2})`$。取 $`x=1`$ 的乘积为 $`1/\mathfrak S(2)`$，见 [004](004-truncation.md)。由两次调和求和及支配收敛，

```math
 G_0(D)\sim\frac{\log^2D}{2\mathfrak S(2)}.
```

每次将一个奇素数处的两根改成一根，总和从 $`A+aB`$ 变成 $`A+bB`$，其中 $`a=2/(l-2),\ b=1/(l-1)`$，去掉该素数的截断和满足 $`A=A(D)\ge B=A(D/l)`$。前后比至多 $`(1+a)/(1+b)=(l-1)/(l-2)`$。故

```math
 G(D)\ge (1-o(1))\frac{\log^2D}{2\mathfrak S(urv)},\qquad
 \mathfrak S(urv)/\mathfrak S(v)=1+O(H/z).
```

最后 $`\log p\le H(1-t_u)+O(1)`$ 而 $`\log D=H(1-t_u)/2+o(H)`$，得到 (1)。

**方向。** 此界的参照是 $`v\mathfrak S(v)`$。即使把所有上界取等，式中也没有 $`(P*P)(v)`$ 的下限。下一步检验能否用一个长素数的余类分布反向保证这些真实合数行有足够质量，再与同一反射的素端一起测量。

Lean 核线性换元、域上根重合、单素比较、取整与系数代数。筛与渐近是纸面证明。
