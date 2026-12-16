# 520 · 两枚素数同时越界时，何时不能先删这一层

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightKagu.lean)

沿用 [519](519-height-hoatzin.md) 的 $`H,h,I,v,Q_0,R`$，取 $`u=H^\alpha h^\beta`$，其中 $`0<\alpha<1`$、$`\beta`$ 固定，519 的指数上界可取稍大的数。设

```math
 {\cal P}=(R,Q_0]\cap\{\text{primes}\},\qquad
 {\cal D}=\{y\in I:\ pq\mid y\text{ for some }p< q,\ p,q\in{\cal P}\}.
```

同一 $`y`$ 处取两份越界素数的命中向量作积，删对角，取上三角。因 $`R^3>n`$，留下的每行恰有一个非零位置。对 $`F(y)=P(v-y)`$ 或 $`S_y(v)`$，写 $`M_F=\sum_{y\in\mathcal D}F(y)`$。对每个指定和数一致有

```math
 \boxed{M_P\ll n u^2/H^2,\qquad M_S=(2+o(1))n u^2/H^2.} \qquad (1)
```

两种权下本层的变化都可换为同一个常数，换权误差在取绝对值后仍小。

```math
 \boxed{\sum_{y\in{\cal D}}F(y)
 \left|W_R(y)-W_{Q_0}(y)-H\log u\right|
 \ll n u^2\sqrt h/H .} \qquad (2)
```

因此参照权在这一层的**有向差**为 $`(2+o(1))n u^2\log u/H`$。在 $`u=H^{3/8}/\sqrt h`$ 时，除以 $`nH^{-1/4}`$ 趋于 $`3/4`$。宽度增至 $`H^{3/8}`$ 就超过步长约 $`h`$ 倍。若 $`u=o(H^{3/8}/\sqrt h)`$，则两种权下分别取绝对值也可删去本层的变化。这个分界只针对给定参数族和这种删项方式。

## 1. 两种权共用的矩界

写 $`y=apq,\ A=\exp(2u)`$，则 $`a\le A<R`$。固定 $`p\in\mathcal P`$ 和 $`a`$，对 $`q\in\mathcal P`$、$`q\ne p`$、$`apq\in I`$ 有

```math
 \sum_q F(apq)\ll\frac{n}{apH} S_a(v). \qquad(3)
```

若 $`(ap,v)>1`$，则 $`v-apq>T>ap`$ 排除真实素数，参照也为零。否则参照用 $`S_{apq}\ll S_a`$ 和素数定理。真实权按 [518 第 4 节](518-height-coucal.md) 筛 $`q,v-apq`$，长度上界 $`n/(ap)\ge n^{1/2-o(1)}`$。在 $`\ell\le n^{1/100}`$ 处，整除 $`av`$ 时禁一类，其余禁两类。因 $`p`$ 更大，完整分母的倒数为

```math
 \prod_\ell (1-1/\ell)^2
 \prod_\ell\frac{1-\nu_\ell/\ell}{(1-1/\ell)^2}
 \ll H^{-2}S_a(v).
```

只乘筛中素数，$`\nu_\ell`$ 是禁类数。第二积由 [490](490-height-kittiwake.md) 的局部因子给出，未筛处小于一的因子之积有绝对正下界。按 518 的对数期望截断分母，乘回对数即得 (3)。

记 $`\omega`$ 为不同素因子数。把正和扩充到素因子都不超过 $`A`$ 的全部整数，可得

```math
 \sum_{a\le A}\frac{S_a(v)}a
 \left(1+\frac{(\omega(a)-\log u)^2}h\right)\ll u. \qquad (4)
```

事实上 $`g(a)=S_a(v)/\mathfrak S(v)`$ 积性，$`g(\ell^j)=g(\ell)`$ 对 $`j\ge1`$ 成立，$`\ell\mid v`$ 时为零，其余为 $`(\ell-1)/(\ell-2)`$。扩充后不带括号的总质量是

```math
 \mathfrak S(v)\prod_{\ell\le A}\left(1+\frac{g(\ell)}{\ell-1}\right)\ll\log A .
```

与 Mertens 乘积相比，整除 $`v`$ 的小素数恰抵消，其余小素数处修正为 $`1+O(1/\ell^2)`$，超过 $`A`$ 且整除 $`v`$ 的局部损失至多 $`\exp(O(H/A))`$。归一后各素数是否出现相互独立，出现概率为 $`g(\ell)/(\ell-1+g(\ell))`$。故 $`\omega`$ 的方差至多其均值，均值为 $`\log\log A+O(\log h)`$。这里去掉 $`\ell\mid v`$ 的倒数和时，在 $`H`$ 处分开即可。因 $`(\log h)^2=O(h)`$，得到 (4)。

对 (3) 用 (4)，再用 $`\sum_{p\in\mathcal P}1/p\ll u/H`$ 及 Cauchy，得两种 $`M_F`$ 的上界和

```math
 \sum_{{\cal D}}F(y)|\omega(a)-\log u|\ll n u^2\sqrt h/H^2 . \qquad (5)
```

若有越界素数满足 $`\log(\sqrt n/p)<u/\sqrt h`$，称为边缘。取它当 (3) 中的 $`p`$，相应倒数和仅 $`O(u/(H\sqrt h))`$，故边缘总质量上界另省 $`\sqrt h`$。

## 2. 参照质量的首项

去掉边缘及整除 $`v`$ 的 $`p,q`$。置 $`X=n/(pq)`$，有 $`\log X\ge 2u/\sqrt h`$。此时 $`S_{apq}=S_a(1+O(1/R))`$。用 [514 第 4 节](514-height-cotinga.md) 在 $`d=1`$ 时的 $`r`$，有

```math
 \sum_{apq\in I} S_a(v)=\frac{|I|}{pq}
 +O\left(X^{1-1/h}h^{O(1)}\right).
```

这里 $`|I|`$ 为实长度。倍数计数误差至多 $`O(\min(1,X/c))`$，而 $`\sum |r(c)|/c^{1-1/h}\ll h^{O(1)}`$，因整除 $`v`$ 的素数按 $`H`$ 分割，其余处收敛。故误差是 $`o(X)`$。实际和数都有 $`|I|\sim n`$。去边缘及整除 $`v`$ 的素数后，素数定理给出 $`p`$ 的倒数和为 $`(2+o(1))u/H`$，对角项至多 $`O(1/R)`$。平方去对角再除二得到 (1)。

## 3. 保留有向差

在 $`\mathcal D`$ 上有

```math
 W_R=(\omega(a)-1)_+\log(pq),\qquad
 W_{Q_0}=\log(pq)+
 \sum_{t\in\{p,q\}}\ \sum_{\substack{r\mid a,\ r\ {\rm prime}\\tr>Q_0}}\log(tr).
```

因为 $`a<R`$，$`pq>Q_0`$，且越界素数均只出现一次。边缘以外，内和要求 $`\log r>u/\sqrt h-B\log H\ge u/(2\sqrt h)`$，故每个内和至多 $`4\sqrt h`$ 项。在边缘用 $`W_{Q_0}\ll H(1+\omega(a))`$，再用 (5) 和边缘质量上界。于是 $`\sum_{\mathcal D}F W_{Q_0}\ll nu^2\sqrt h/H`$。对 $`W_R`$ 再用 (5)、$`|\log(pq)-H|\le2u`$ 和 $`u\sqrt h=o(H)`$，即得 (2)。若 $`p=q`$ 另计，位置数至多 $`n\sum_{p>R}p^{-2}\ll n/R`$，权及读数至多付固定对数幂。

在临界宽度，真实减参照在本层的有向差为 $`H\log u\,(M_P-M_S)+o(s)`$。这里没有证明 $`M_P`$ 具有 (1) 的参照主项，也未排除本层与其他行抵消。[519](519-height-hoatzin.md) 正是先把它们合并。下一步回到单个 $`Q_0`$，按越界素数对是否有共同因子整理。

Lean 核验去对角、三因子限制、计数、二阶矩代数和带符号的误差传递。上筛、算术平均与渐近为纸面推导。