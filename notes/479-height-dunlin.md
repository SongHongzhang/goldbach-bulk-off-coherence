# 479 · 奇除数变换把实际中心主弧压到线性量级

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightDunlin.lean)

用 [478](478-height-smew.md) 的 $`n=2^a b`$ 及 $`\mathcal D`$，以 $`M_0(n)`$ 记实际主弧的中心项，移位平均另记 $`M_1(n)`$。令 $`H=\log n,h=1+\log H,V(t)=\varphi(t)/t`$，沿用 [001 第 2 节](001-multiples-of-six.md) 的 $`C,f,g,H_Q`$，这里 $`C`$ 是孪生素数常数，$`e`$ 限奇平方自由数，$`p`$ 限素数。定义

```math
 B(n)=2C\sum_{e\mid b} f(e)V(b/e).
```

将证明

```math
 \boxed{\frac{\mathcal D M_0(n)}n
 =2C\sum_{e\mid b,\ e\le Q(n)} f(e)V(b/e)+O(1/h),} \qquad (1)
```

且右侧的截断主项介于 $`(1/2-O(1/h))B(n)`$ 与 $`B(n)`$ 之间，$`B(n)\asymp1`$。这里的 $`O(1/h)`$ 用于确定量级，可能和 [478 式 (2)](478-height-smew.md) 的余量同阶。下文还给出可用于该式的更精确版本。

## 1. 先统一各小表的截点

写 $`Q=Q(n)`$，对 $`d\mid b,d\le\sqrt n`$，有 $`Q'=Q(n/d)\asymp Q`$ 且 $`0\le Q-Q'\ll H(1+\log d)`$，这包括取整。按 001 的证明，各小表除以自身中心后，Ramanujan 展开的误差可取 $`O(H^{-3})`$。将分母上限及 sinc 平方积分的参数从 $`Q'`$ 换成 $`Q`$，代价至多

```math
 O\left(h^2(1+\log d)/H\right).
```

事实上系数绝对值至多 $`1/\varphi(q)\ll h/q`$。新增区间按长度求和。对原分母，积分函数满足 $`|xT'(x)|\ll1`$，故每项变化只需乘 $`O((1+\log d)/H)`$。最后 $`\sum_{q\le Q}1/q\ll h`$。

由 [004 第 1 节](004-truncation.md) 的除数对数矩，$`\sum_{d\mid b}|\mu(d)|(1+\log d)/d\ll h^2`$。对 $`d>\sqrt n`$，原表用全圆能量 $`O((n/d)H^2)`$，换后级数用上面的绝对界，总代价至多 $`O(H^2\tau_0(n)/\sqrt n)`$。所以把固定截点的正除数展开代入可得

```math
 \boxed{\frac{\mathcal D M_0(n)}n
 =\sum_{e\mid b,\ e\le Q}g(e)H_Q(e)V(b/e)+O(h^4/H).} \qquad (2)
```

因为 $`e\mid b/d`$ 等价于 $`d\mid b/e`$，内和恰为 $`\sum_{d\mid b/e}\mu(d)/d=V(b/e)`$，无须 $`d,e`$ 互素。误差是 $`o(V(b))`$，由 Mertens 乘积及大于 $`H`$ 的素因子倒数和有界即得。

## 2. 边界处要保留反演产生的因子

完整和逐素数相乘得到

```math
 B(n)=2C
 \prod_{p\parallel b}\left(1+\frac2{p(p-2)}\right)
 \prod_{p^2\mid b}\left(1+\frac1{p(p-2)}\right).
```

单次整除给 $`1-1/p+1/(p-2)`$，重复整除给 $`(1-1/p)(1+1/(p-2))`$。故它上下都有绝对正常数界。由 [004 第 2 节](004-truncation.md) 的延长估计，奇偶分母两部分分别延长可得

```math
 g(e)H_Q(e)=2Cf(e)+O(g(e)\sqrt{e/Q}).
```

这里对 $`Q/e<2`$ 的缺项也由该误差覆盖。设 $`w_e=g(e)V(b/e)`$。它与 $`f(e)V(b/e)`$ 之比为 $`\prod_{p\mid e}(1-1/(p-1)^2)`$，故总和有界。对 $`e=pu`$，$`p\nmid u`$ 有

```math
 w_{pu}/w_u\le g(p)/(1-1/p)\ll1/p .
```

对 $`\sum_{e\mid b,\ e\le Q}w_e\sqrt{e/Q}`$ 乘 $`\log Q`$，按 [004 第 3 节](004-truncation.md) 拆成 $`\log(Q/e)`$ 与 $`\log e`$。前者因 $`\sqrt t\log(1/t)`$ 在单位区间有界而只花常数。后者展开为素因子的对数和，至多为常数乘

```math
 \sum_{u\mid b,\ u\le Q}w_u\sum_{p\le Q/u}\frac{\log p}{p}\sqrt{\frac p{Q/u}}\ll1
```

由切比雪夫界分段求和即得。这就证明 (1)。

## 3. 实际截断至少留下一半

按 $`f(e)V(b/e)`$ 归一为概率。每个 $`p\mid b`$ 被选中的概率至多为 $`1/p+O(1/p^2)`$，由上面的两个局部因子直接相除可见。因此

```math
 \mathbb E\log e\le\sum_{p\mid b}\frac{\log p}p+O(1)\le\log H+O(1).
```

小于等于 $`H`$ 的部分用 Mertens 估计，余下用 $`\sum_{p\mid b}\log p\le H`$。因 $`\log Q=2\log H+O(1)`$，Markov 不等式给出所需比例。

所以 $`\mathcal D M_0(n)\asymp n`$，即使原表有许多小素因子也成立。下一步研究 $`\mathcal D M_1`$。那里的条件是 $`e\mid n/d\pm2^j`$，不能用 (2) 的正因子直接替换。要检验模乘法子群上的特征是否会让移位平均反而增长。

Lean 核验两重条件求和、除数交换、两个局部因子、权比和留量代数。实际主弧、截断误差、概率及渐近为纸面证明。
