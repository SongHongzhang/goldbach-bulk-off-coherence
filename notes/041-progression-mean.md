# 041 · 用等差数列平均检验中心修正

2026-12-14 · [题面](../README.md) · [前一篇](040-even-bias.md) · [Lean](../lean/ProgressionMean.lean)

[039](039-arc-residue.md) 在一个未证积分估计下得到中心修正。这里证明，**即使没有这个估计，冻结命题本身也要求修正后的显式表达式不能持续低于题面常数**。方法是在短于和数任意固定正幂的模数上，对原题积分取平均。这个平均既保留例外特征，也保留小素数对主弧截尾的影响。

## 1. 纸面结论

设 $`n`$ 为充分大的偶数，令 $`H=\log n`$、$`h=\log H`$、$`Y=\exp(c_0H/h)`$。常数 $`c_0>0`$ 在 [038](038-arc-exception.md) 和 039 的要求下再取充分小。记 $`J(n)`$ 为题面规定的实部，$`M(n)`$ 为原题的中心主弧项。令

```math
 P_n=\mathfrak S(n)+K_n-\frac{M(n)}n ,
 \qquad (1)
```

本篇的 $`P_n`$ 是实数。$`K_n`$ 取 039 式 (1)，即 [036](036-arc-list.md) 的表有导子 $`d\le Y`$ 的本原特征 $`\xi`$ 时，写其实零点为 $`\beta=1-\lambda/H`$，置

```math
 b_d(t)=d/(d,t),\qquad
 \theta_d(t)=\xi(-1)\mu(b_d(t))
   \prod_{\substack{p\mid b_d(t)\\p>2}}\frac1{p-2},
 \qquad K_n=\mathfrak S(n)e^{-2\lambda}\theta_d(n).
```

没有这个表项时约定 $`K_n=0`$、$`d=1`$，所有含 $`\theta_d`$ 的项取零。令

```math
 z=H/h^3,\qquad D=\mathrm{lcm}\left(d,\prod_{p\le z}p\right),
 \qquad \mathcal A=\{m\in[n,2n]\cap\mathbb Z:m\equiv n\bmod D\}.
```

以下有一致的单侧比较

```math
 \boxed{\displaystyle P_n\ge
 W_n\frac{\sum_{m\in\mathcal A}J(m)}{\sum_{m\in\mathcal A}m}
 -o(1),\qquad
 W_n=\frac{\mathfrak S(n)}{\mathfrak S_D(n)}=1+o(1),}
 \qquad (2)
```

其中正数 $`\mathfrak S_D`$ 在下一节定义。**每个 $`J(m)`$ 都用和数 $`m`$ 自己的弧、素数范围、移位长度和截断。**

特别地，对偶数取下极限，

```math
 \liminf_{n\to\infty} P_n\ \ge\ \liminf_{n\to\infty} J(n)/n .
 \qquad (3)
```

若冻结命题成立，左边必定至少为 $`-1/1152`$。若对某个固定 $`\delta>0`$ 有 $`P_n\le-1/1152-\delta`$，则对充分大的每个这样的 $`n`$，$`\mathcal A`$ 中至少有比例 $`\gg\delta/h`$ 的和数违反冻结不等式。没有断言这样的 $`n`$ 必定存在。

## 2. 余类中两端的局部因子

设 $`t`$ 为偶数，定义

```math
 \mathfrak S_D(t)=\prod_{p\mid D}\left(1+\frac{c_p(t)}{(p-1)^2}\right)
 =\frac D{\varphi(D)^2}
  \#\{a\bmod D:(a,D)=(t-a,D)=1\}.
 \qquad (4)
```

这里 $`c_p(t)`$ 是 Ramanujan 和。第二式由中国剩余定理得到，模素数的可选数为 $`p-1`$ 或 $`p-2`$，提升到 $`p^j`$ 时再乘 $`p^{j-1}`$。有 $`\mathfrak S_D(t)\ll h`$，因为 $`D/\varphi(D)\ll h`$。令 $`\mathbb E_t`$ 为在 (4) 所数的类上的均匀平均。当 $`d>1`$ 时，把 $`\xi`$ 拉回到这些类，得到

```math
 \mathbb E_t\xi(a)=O(H^{-10}),\qquad
 \mathbb E_t[\xi(a)\xi(t-a)]=\theta_d(t).
 \qquad (5)
```

对奇素数 $`p\mid d`$，导子中其指数为 1。若 $`p\mid t`$，一阶平均为零，乘积恒为 $`\xi_p(-1)`$。若 $`p\nmid t`$，记局部特征为 $`\eta=\xi_p`$，则

```math
 \sum_{a\ne0,t}\eta(a)=-\eta(t),\qquad
 \sum_{a\ne0,t}\eta(a)\eta(t-a)=-\eta(-1).
```

第二式用 $`a/(t-a)`$ 换元，遍历除 $`-1`$ 外的非零元素，且 $`\eta`$ 在单位上等于其倒数。两式都要除以 $`p-2`$。

若 $`2^j`$ 恰整除 $`d`$，则 $`j=2`$ 或 $`3`$，见 038 第 3 节。在奇数 $`a`$ 上一阶平均为零。二阶乘积为 $`\xi_2(-1)\xi_2(1-t/a)`$，其中除法在单位群中进行。若 $`2^j\mid t`$，第二因子为 1。若 $`2^{j-1}`$ 恰整除 $`t`$，第二因子为 $`-1`$，由本原性得到。剩余情形是 $`j=3`$ 且 $`t\equiv2\bmod4`$，此时 $`1-t/a`$ 在模 8 下等量取 3 和 7，两值相差乘子 5，其特征值为 $`-1`$。因此乘积平均为零。

合并即得二阶公式。对奇平方自由数 $`b`$，$`\prod_{p\mid b}1/(p-2)\ll b^{-1/2}`$，因为 $`p\ge5`$ 时 $`p-2\ge\sqrt p`$。所以一阶平均至多 $`O(d^{-1/2})`$，再用 036 的导子超过任意固定对数幂。也有 $`|\theta_d(t)|\ll b_d(t)^{-1/2}`$。

## 3. 同一模数上的素数前缀估计

由素数定理，$`\log D\ge(1+o(1))z`$，且 $`\log D\le 2c_0H/h`$ 最终成立。对每个模 $`D`$ 单位类 $`a`$，一致地有

```math
 \sum_{\substack{p\le x\\p\equiv a\bmod D}}\log p
 =\frac{x}{\varphi(D)}(1-\xi(a)e^{-\lambda})
 +O\left(\frac{n H^{-1/2}}{\varphi(D)}\right)
 \qquad(0\le x\le3n),
 \qquad (6)
```

当 $`d=1`$ 时括号内取 1。这里 $`p`$ 为素数。

用 [Tao 讲义的定量 Linnik 定理 2](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/)。只在 $`(n/2)^{1/100}\le x\le3n`$ 使用，满足 $`x\ge D^C`$ 对任意预先给定的常数 $`C`$。把讲义中的极小实零点参数阈值固定在一个小于 $`e^{-1}`$ 的正常数。两种情形中，相对于 $`x/\varphi(D)`$，定理误差都可压到 $`O(H^{-10})`$。这是因为 $`\log x/\log D\ge h/(220c_0)`$，且 $`(\log D)^2/D`$ 比任何固定负对数幂都小。去掉素数幂的绝对误差 $`O(\sqrt x\log^2 x)`$ 也合格。

若 $`d>1`$，则 $`(1-\beta)\log D\le8\cdot10^6c_0`$，取 $`c_0`$ 足够小即可用定理的例外零点情形。诱导到模 $`D`$ 不消去该零点。

若 $`d=1`$，此时 $`D\le Y`$。定理若出现例外零点 $`\beta'`$，必有 $`(1-\beta')H>h`$。否则取 $`P=(n/2)^{1/100}`$，在 $`(P,2P]`$ 用定理的两端前缀估计，乘以这个例外特征后对各单位类求和。主特征项消失，得到

```math
 \sum_{P< p\le 2P}\xi'(p)\log p
 =-\int_P^{2P} v^{\beta'-1}\,dv+O(PH^{-10}).
```

这里 $`p>D`$，所以可用本原来源 $`\xi'`$。右边模长 $`\gg P/H`$。若不在表内，036 式 (1) 对每个子区间的上界经分部求和仅为 $`O(PH^{-169})`$，矛盾，右端点单独计入至多多出 $`O(H)`$。故该例外项在 $`x\le3n`$ 的绝对大小为 $`O(n/(H\varphi(D)))`$，可以吸收。

最后当 $`d>1`$，$`x^\beta/\beta=xe^{-\lambda}+O(nh/H)`$，因为对 $`0\le v\le3`$、$`3/4\le b\le1`$，$`v^b/b`$ 关于 $`b`$ 的导数一致有界，取 $`v=x/n`$。低于使用定理的下端时用单调性。因此 (6) 成立。

## 4. 对和数求平均，移位的修正消失

令 $`R(v)`$ 为和数 $`v`$ 的全部对数权有序素数对计数。设 $`B=\sum_{m\in\mathcal A}m=3n^2/(2D)+O(n)`$。对 $`l=0`$ 或 $`l=\pm2^i`$、$`1\le i\le L_n`$，写 $`t=n+l`$，则

```math
 \frac1B\sum_{m\in\mathcal A}R(m+l)
 =\mathfrak S_D(t)\left(1+e^{-2\lambda}\theta_d(t)\right)+o(1).
 \qquad (7)
```

对一对可配的单位类 $`a,t-a`$，素数所在区域是 $`x,y>0`$、$`n+l\le x+y\le2n+l`$。对 $`y`$ 用 (6) 的两端差，然后对 $`x`$ 分部求和。截线长度作为 $`x`$ 的函数上界与总变差都是 $`O(n)`$，开闭端点改变一个素数至多损失 $`O(H)`$。于是这对类贡献

```math
 \frac{3n^2/2+nl}{\varphi(D)^2}
 (1-e^{-\lambda}\xi(a))(1-e^{-\lambda}\xi(t-a))
 +O\left(\frac{n^2 H^{-1/2}}{\varphi(D)^2}\right).
```

一端非单位的总贡献 $`O(n\log D)`$，因为该素数整除 $`D`$。除以 $`B`$ 再用 (4)、(5)，所有误差为 $`o(1)`$，得到 (7)。

还需要同一等差数列上的奇异级数平均。对 $`v=m+l`$，

```math
 \frac1B\sum_{m\in\mathcal A} v\mathfrak S(v)
 =\mathfrak S_D(t)+o(1).
 \qquad (8)
```

在 $`D`$ 之外，由对数相加和两个乘积均为 $`O(h)`$，有

```math
 |\mathfrak S(v)-\mathfrak S_D(t)|
 \ll h\left(\frac1z+\sum_{p\mid v,\ p\nmid D}\frac1p\right).
```

对 $`p\nmid D`$，整除频率至多为 $`1/p+O(D/n)`$，且 $`p>z`$。乘 $`1/p`$ 后求和，再乘 $`h`$ 仍趋于零。把 $`v`$ 换成 $`m`$ 引起的相对误差为 $`O(n^{-1/2})`$，得 (8)。

将 [031 式 (2)](031-parity-transfer.md) 在每个 $`m`$ 展开，可得

```math
 J(m)=R(m)-M(m)
 -\frac1{2L_n}\sum_{i=1}^{L_n}\sum_{\pm}
 \left(R(m\pm2^i)-(m\pm2^i)\mathfrak S(m\pm2^i)\right)+o(n).
 \qquad (9)
```

这里由 [030 式 (1)、(4)](030-exponential.md) 的单位圆估计有 $`R(v)/v\ll h`$。$`L_m=L_n+O(1)`$，因此把移位长度换成 $`L_n`$ 的代价为 $`O(nh/H)`$。

对 (9) 中移位的差使用 (7)、(8)。当 $`b_d(t)\ge H^{26}`$ 时，由 (5) 后的界，修正仅为 $`O(hH^{-13})`$。对其余移位，若 $`d>1`$，同号的两个指数 $`i<j`$ 满足

```math
 d_{\rm odd}\le H^{52}2^{j-i}.
```

这是 [037 第 5 节](037-arc-lift.md) 的整除关系。因 $`d`$ 的 2 部分至多为 8，$`\log d_{\rm odd}/h\to\infty`$，这些移位的比例为 $`o(1/h)`$，可支付 $`O(h)`$ 的逐项代价。故移位的差合计只贡献 $`o(1)`$。整个证明只对和数取了一次平均，每个移位均使用同一集合 $`\mathcal A`$。

## 5. 保留题面中的分母截断

用 $`Q=\lfloor\log_2(n+2)\rfloor^2`$ 和 [001](001-multiples-of-six.md) 的 $`T(u)=\int_{-u}^u(\sin(\pi x)/(\pi x))^2dx`$，对 $`x>0`$ 写

```math
 C_D(x)=\sum_{q\mid D,\ q\le x}
 \frac{\mu(q)^2 c_q(n)}{\varphi(q)^2}T(x/q).
```

有

```math
 \frac1B\sum_{m\in\mathcal A}M(m)=C_D(Q)+o(1).
 \qquad (10)
```

先用 001 第 2 节的公式。由 $`Q_m=Q+O(H)`$，在原有分母上改变积分限，只需用 $`\sup_{u>0}u|T'(u)|\ll1`$ 和 [033 第 5 节](033-rational-twist.md) 的绝对系数和 $`O(h)`$。新增的 $`O(H)`$ 个分母每个至多贡献 $`1/\varphi(q)\ll h/H^2`$。故可一致改用 $`Q`$。对每个既约分子，$`e(-am/q)`$ 在步长 $`D`$ 上的周期和为零，除非 $`q\mid D`$。即使带 $`m`$ 权，零均值部分的和也只有 $`O(nq)`$，由分部求和得到。在 $`q\le Q`$ 上求和，除以 $`B`$，这部分为 $`o(1)`$。其余分母的和恒取 $`c_q(n)`$，即得 (10)。

由 (7)–(10)，我们已证明无条件的纸面平均公式

```math
 \boxed{\displaystyle
 \frac{\sum_{m\in\mathcal A}J(m)}B=
 \mathfrak S_D(n)\left(1+e^{-2\lambda}\theta_d(n)\right)-C_D(Q)+o(1).}
 \qquad (11)
```

## 6. 比较省略素数前后的主弧

要推出 (2)，还需证明 $`M(n)/n\le W_n C_D(Q)+o(1)`$。此处不能直接声称 $`C_D`$ 单调，因为不整除 $`n`$ 的素数会引入负号。

先证明对 $`0<x\le Q`$ 一致有

```math
 C_D(x)\le C_D(Q)+O(1).
 \qquad (12)
```

令 $`w(g)=\mu(g)^2/\varphi(g)`$。照 [004 第 2 节](004-truncation.md) 将平方自由分母写成 $`gb`$，$`g\mid(D,n)`$、$`b\mid D`$、$`(b,n)=1`$。对 $`u\ge1`$，

```math
 \sum_{\substack{b\mid D,\ b\le u\\ (b,n)=1}}
 \frac{\mu(b)}{\varphi(b)^2}T(u/b)=
 \prod_{p\mid D,\ p\nmid n}\left(1-\frac1{(p-1)^2}\right)
 +O(u^{-1/2}).
```

误差用 $`\sum_b\mu(b)^2\sqrt b/\varphi(b)^2<\infty`$。令 $`u=x/g`$ 并乘 $`w(g)`$ 求和，由 004 第 3 节 $`\sum_{g\le x}w(g)\sqrt{g/x}\ll1`$。于是 $`C_D(x)`$ 与一个非负常数乘 $`\sum_{g\mid(D,n),g\le x}w(g)`$ 相差 $`O(1)`$，这也包括 $`x<1`$。因此 (12) 成立。

记 $`E`$ 为所有整除 $`n`$ 却不整除 $`D`$ 的素数的乘积，$`V=\sum_{r\mid E}w(r)`$。有

```math
 V=1+o(1),\qquad W_n=V(1+O(1/z)).
```

因为对 $`z< p\le H`$，所有素数的倒数和由 Mertens 估计为 $`o(1)`$，而 $`p\mid n`$、$`p>H`$ 的倒数和至多 $`1/h`$。第二式用剩余素数的绝对收敛乘积。

原题中心主弧公式中，含有某个 $`p\nmid Dn`$ 的分母合计绝对贡献 $`O(h/z)`$，由 033 的绝对乘积提取一个大于 $`z`$ 的平方衰减因子即可。其余分母唯一拆成 $`r\mid E`$ 与 $`D`$ 的平方自由除数的乘积。因此

```math
 \frac{M(n)}n=\sum_{r\mid E}w(r)C_D(Q/r)+o(1)
 \le V C_D(Q)+O(V-1)+o(1)
 =W_n C_D(Q)+o(1).
```

关键是 (12) 中的有界损失只在 $`r>1`$ 时支付。最后使用 $`|C_D(Q)|\ll h`$。将 (11) 乘以 $`W_n`$ 后比较，即得 (2)。

## 7. 结论的强度

式 (3) 由 (2) 直接取下极限得到。若右侧有限，可先给全部 $`m\ge n`$ 的 $`J(m)/m`$ 取同一个常数下界，再令该常数上升到下极限。若 $`P_n\le-1/1152-\delta`$，则 (11) 左边最终至多为 $`-1/1152-\delta/2`$。由 (9) 和其中各项的界，$`|J(m)|/m\ll h`$，且 $`m\in[n,2n]`$，故失败项数占比 $`\gg\delta/h`$。

若还能证明 039 式 (2) 的积分估计，则由该文式 (3)，两边的下极限相等。即便如此，恰好等于 $`-1/1152`$ 时，趋零误差仍不能决定冻结命题的最终逐点不等式。现阶段 (3) 只给必要条件。

[ProgressionMean.lean](../lean/ProgressionMean.lean) 用 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/ProgressionMean.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.ProgressionMean.pair | 有限域上非零和数的二次特征配对，使用 Mathlib 的 Jacobi 和 |
| BOC.ProgressionMean.single | 同一约束下的一阶和 |
| BOC.ProgressionMean.mix | 将有界比较误差限制在附加权重上 |
| BOC.ProgressionMean.compare | 从平均的下界传到单点表达式的代数步骤 |
| BOC.ProgressionMean.failures | 从平均差距到失败项权重的有限和界 |

解析输入、主弧比较、平均公式与必要条件仍为纸面推导。下一步把导子已含素数与可自由补入的素数分开，检验哪些导子会让 (1) 的负项超过截尾。冻结命题未证。
