# 583 · 余因子的乘积节省给出公共上筛，一张图保留中心减移位

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightCurrawong.lean)

用 [579](579-height-gerygone.md) 的剩余区，写 $`M=X^{201/200}`$。将素数标记扩大到整数 $`p,q>Y`$，仍要求

```math
 pt+qu=v,\quad pq>M,\quad t,u>1,\quad R(t)=R(u)=1.
```

这里 $`X/3\le v\le3X`$ 为偶数，$`R`$ 表示没有不超过 $`z`$ 的素因子，见 [575](575-height-auklet.md)。本篇用 $`W=(\log p)(\log q)`$，$`I`$ 表示两枚标记都是素数的指示。目标是找一个只依赖 $`pq`$ 的权 $`U_*(pq)\ge I`$，使 $`W U_*`$ 之和可独立估算，移位上的 $`W(U_*-I)`$ 能直接作为非负权。

## 1. 先删例外余因子

由 $`tu\le 9X^{199/200}/4`$，候选余因子对数为 $`O(X^{199/200}H)`$。固定一对，令 $`g=(t,u)`$。若 $`g\nmid v`$ 则无解。否则 $`x=pt`$ 在

```math
 J_{tu}=\{Yt< x< v-Yu:\ x(v-x)>Mtu\}
```

这个区间内走一个模 $`tu/g`$ 的余类。删掉 $`g>1`$ 或 $`(tu,v)>1`$ 的对，在施加筛权**之前**，对全部整数标记的 $`W`$ 总和只花 $`O_A(XH^{-A})`$，任取固定 $`A>0`$。事实上逐对取整只花 $`O(X^{199/200}H^3)`$。主项对 $`g>1`$ 用

```math
 \sum_{\substack{g\mid v,\ g>1\\R(g)=1}}\frac1g
 \le\prod_{\ell\mid v,\ \ell>z}(1-1/\ell)^{-1}-1\ll H/z
```

乘两个调和和、$`v`$ 与对数权上界。对互素但 $`(tu,v)>1`$ 的对，另抽出一个整除 $`v`$ 的大于 $`z`$ 的素数，同样足够。以下只计剩余对，集合记为 $`\mathcal T_v`$。

## 2. 全部和数共用的权

令 $`D=X^{1/1000}`$，对素数 $`\ell\le D`$ 取 $`a_2=1/2`$、奇素数 $`a_\ell=2/\ell`$。按 [568 第 3 节](568-height-barbthroat.md) 以 $`a_\ell`$ 为禁根率取平方自由 $`d\le D`$ 上的 Selberg 系数 $`\Lambda_d`$。定义

```math
 U_*(m)=\left(\sum_{d\mid m,\ d\le D}\Lambda_d\right)^2,\qquad
 Q(b)=\sum_{d,e\le D}\Lambda_d\Lambda_e\prod_{\ell\mid[d,e]} b_\ell.
```

该节反演给 $`\Lambda_1=1,\ |\Lambda_d|\le1`$，所以 $`0\le U_*(pq)\le X^{o(1)}`$，在双素数上等于一。又 $`Q(a)=1/G`$，其中 $`G`$ 为 $`\prod_{\ell\mid d}a_\ell/(1-a_\ell)`$ 在上述平方自由数上的和。只用 $`\ell\le D^{1/8}`$ 的全乘积，归一化后 $`\log d`$ 的期望为 $`(1/4+o(1))\log D`$。截到 $`D`$ 仍保留一半以上，故由 Mertens 乘积有 $`Q(a)\ll H^{-2}`$。

取 $`b_\ell(v)=(2-[\ell\mid v])/\ell`$。把 $`Q`$ 看成独立禁根指示下除数和平方的期望。从 $`a`$ 换到 $`b(v)`$，每个样本的概率比至多

```math
 \prod_{\ell\mid v,\ 2<\ell\le D}\frac{\ell-1}{\ell-2}\ll\mathfrak S(v).
```

反向只计所有禁根均未命中，得 $`Q(b(v))\gg\mathfrak S(v)/H^2`$，因为遗漏的大于 $`D`$ 的素因子乘积修正为 $`1+O(H/D)`$。故 $`Q(b(v))\asymp\mathfrak S(v)/H^2`$。

## 3. 实际基线

固定剩余对，写 $`p=p_0+uj,\ q=q_0-tj`$。模 $`\ell`$ 两根重合当且仅当 $`\ell\mid v`$ 且 $`\ell\nmid tu`$。若 $`\ell\mid tu`$，恰有一条线性式是非零常数。实际禁根率为 $`b'_\ell=b_\ell(v)-[\ell\mid tu]/\ell`$。按同一个均匀数耦合各处指示，两个样本不一致的概率 $`\ll H/z`$。禁根命中数为 $`k`$ 时，平方权的平方至多 $`16^k`$，其期望至多 $`\prod_{\ell\le D}(1+15a_\ell)=H^{O(1)}`$。由 Cauchy 得 $`Q(b')=Q(b(v))+O_A(H^{-A})`$。

设 $`B(v)`$ 为剩余对上的 $`W U_*`$ 总和。展开平方，对 $`[d,e]`$ 每个允许的命中余类作积分近似。对数乘积的上界和总变差均为 $`O(H^2)`$，命中余类数至多 $`2^{\omega([d,e])}=X^{o(1)}`$。合计取整费用为 $`X^{199/200+2/1000+o(1)}`$。因此

```math
 \boxed{B(v)=B_0(v)+O_A(XH^{-A}),\qquad
 B_0(v)=Q(b(v))\sum_{(t,u)\in\mathcal T_v}\frac1{tu}
 \int_{J_{tu}}\log(x/t)\log((v-x)/u)\,dx.} \qquad (1)
```

按 Euler 乘积 $`\sum_{t\le4X,R(t)=1}1/t\ll HV`$，从而 $`B_0(v)\ll v\mathfrak S(v)(HV)^2`$。这里 $`V=\prod_{\ell\le z}(1-1/\ell)`$。主项不使用大标记的素性。

## 4. 只需一次秩下界

用横线表示题定正负幂移位平均，$`\mathcal D_n f=f(n)-\overline f`$。把中心与各移位的剩余解叠到同一对整数坐标 $`p,q`$ 上，颜色为 $`(v,t,u,p+q)`$。令 $`H_0=\log(4X)`$。中心权取 $`WI/H_0^2`$，移位权取 $`W(U_*-I)/(2L(n)H_0^2)`$。各权在 $`[0,X^{o(1)}]`$。按 $`x=pt`$ 及 $`v-x=qu`$ 的约数界，边数至多 $`X^{1+o(1)}`$，每行每列度数至多 $`X^{1/2+o(1)}`$，已经包括全部偏移。

固定 [582](582-height-stonechat.md) 同时成功的抽样，令 $`Z_n`$ 为模二秩或二进中点值的指数。由 (1) 和第 1 节，

```math
 H_0^2 Z_n/\tau=\mathcal D_n C_1+\overline{B_0}+o(X).
```

令 $`A_1(v)`$ 为 579 式 (2) 从 $`C_1(v)`$ 中减去的完整参照。按 [576 第 3 节](576-height-fantail.md)，下式对每个充分大偶数成立就足够

```math
 \boxed{\frac{H_0^2 Z_n}{\tau}\ge\overline{B_0}
 +\mathcal D_n A_1-n\big(\mathfrak S(n)-a_0(n)+1/2304\big).} \qquad (2)
```

(2) 仍待证。若只对上筛取总量，无法保证它的补量。下一步在标记乘积刚越过原截点的区域保留行内抵消，检验有无新的逐行估计，可同时缩小所需的图和基线。

Lean 核验区间、行列式、概率比、幂次和有向预算等有限步骤。筛、积分、局部值与冻结题面的归约是纸面推导。
