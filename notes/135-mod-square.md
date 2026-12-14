# 135 · 任意剩余类上的真实配对均方

2026-12-14 · [题面](../README.md) · [素数和估计](134-mod-pair.md) · [主弧比较](004-truncation.md) · [Lean](../lean/ModSquare.lean)

假设 Dirichlet GRH。取 $`H=\log X,\ h=\log H`$。令 $`W`$ 为任意偶数，$`N=X/W\ge4`$。对任意偶剩余类 $`t\bmod W`$，有一致的纸面估计

```math
 \boxed{\displaystyle
 \sum_{\substack{X/2\le v\le 5X/2\\v\equiv t\bmod W}}
 \left|\frac{R(v)}v-\mathfrak S(v)\right|^2
 \ll H^3\sqrt N .}\qquad (1)
```

$`R(v)`$ 计全部有序素数对，权为两个对数的乘积。这里 $`\mathfrak S(v)`$ 是**完整**奇异级数。对于 $`X< n\le2X`$ 中任一偶剩余类，违反题面下界的项数也是 $`O(H^3\sqrt N)`$。因此只要 $`N/H^6\to\infty`$，达标比例就趋于 1。这个结论允许先指定任意一条数列，包括比 $`X^{3/8}`$ 短得多的数列。模数小时，[096](096-step-recovery.md) 所引的全局均方可给更强的界。

## 1. 在数列的指标上取傅里叶变换

沿用 [134](134-mod-pair.md) 的 $`g,F`$，但把频率写为 $`\theta/W`$。对模 $`W`$ 的单位 $`r`$，令

```math
 S_r(\theta)=\sum_{p\equiv r\bmod W}(\log p)g(p/X)e(p\theta/W),
 \qquad P_t(S)=\sum_{r\in I_t} S_r S_{t-r},
```

其中 $`I_t`$ 要求 $`r,t-r`$ 都是单位。$`P_t(S)e(-t\theta/W)`$ 有周期 1，其第 $`(v-t)/W`$ 个系数等于 $`R(v)+O(H^3)`$。误差来自整除 $`W`$ 的素数，$`v`$ 在 (1) 的范围内故两端的 $`g`$ 都为 1。相同 $`r`$ 的不同素数之差为 $`W`$ 的非零倍数，正交性与切比雪夫估计给出

```math
 \int_0^1\|S\|_2^2\,d\theta\ll XH .\qquad (2)
```

范数是在单位类指标上取的欧氏范数。

## 2. 细分剩余类，再合并

令 $`Q=\lfloor\sqrt N\rfloor`$，仅在本篇表示辅助分母上限。在实轴上每个既约分数 $`a/q,\ q\le Q`$ 周围取区间

```math
 |\theta-a/q|\le 1/(3qQ),\qquad u=N(\theta-a/q).
```

这些区间互不相交，因为不同分数至少相距 $`1/(qq')`$。在区间内且 $`(q,W)=1`$ 时，取整数 $`b,d`$ 使 $`bq+dW=1`$，置

```math
 B_r(\theta)=XF(u)\frac{\mu(q)}{\varphi(Wq)}e(abr/W).
```

其余地方置 $`B_r=0`$。由定义，$`B_r(\theta+1)=e(r/W)B_r(\theta)`$，故与 $`S`$ 有相同的周期变换。将证明

```math
 \sup_\theta\|S-B\|_2^2\ll X H^2 Q,\qquad
 \int_0^1\|B\|_2^2\,d\theta\ll XH .\qquad (3)
```

在区间内直接用该分数，区间外用 Dirichlet 逼近选 $`q\le Q,\ |\theta-a/q|\le1/(qQ)`$ 的既约分数。两种情形均有 $`q(1+|u|)\ll Q`$。把每个 $`r`$ 细分成模 $`Wq`$ 的单位类 $`l`$，删去 $`p\mid q`$ 对向量的范数影响至多 $`\log q`$。每个细类中的相位为 $`e(al/(Wq))e(up/X)`$。在细类先减去 $`XF(u)/\varphi(Wq)`$，再乘第一个相位。由 134 式 (2)、(3)，所有细类的误差平方和为 $`O(XH^2(1+|u|))`$，这里 $`Wq\le X`$。按 $`r`$ 合并，每行至多 $`q`$ 项，Cauchy 损失的因子恰可用上面的 $`q(1+|u|)`$ 控制。

若有素数 $`p\mid(q,W)`$，细类平移 $`Wq/p`$ 保持单位条件和粗类，因子 $`e(a/p)\ne1`$，所以主项消失。否则由中国剩余定理，各细类相位和正是 $`e(abr/W)\mu(q)`$。这给出区间内的 $`B`$。在区间外，$`|u|\ge N/(3qQ)`$，由 $`F(u)\ll(1+|u|)^{-1}`$，尚未置零的主向量平方范数至多为

```math
 \ll\frac{X^2}{\varphi(W)\varphi(q)^2}
       \left(\frac{qQ}N\right)^2\ll Xh^3 .
```

最后用了 $`m/\varphi(m)\ll h`$ 对 $`m\le X`$ 成立。故置零仍满足 (3) 第一式。对第二式，以 $`du/N`$ 积分并数分子，得

```math
 \int_0^1\|B\|_2^2\,d\theta
 \ll X\frac W{\varphi(W)}
     \sum_{\substack{q\le Q\\(q,W)=1}}\frac{\mu^2(q)}{\varphi(q)}
 \ll X\prod_{p\le X}(1-1/p)^{-1}\ll XH
```

关键是两个乘积所涉及的素数互不相交。

## 3. 先控制配对误差，再求主项的系数

在 $`I_t`$ 上 $`r\mapsto t-r`$ 是置换。两次 Cauchy 给出

```math
 |P_t(S)-P_t(B)|^2\le
 2\|S-B\|_2^2(\|S\|_2^2+\|B\|_2^2).
```

结合 (2)、(3)，对 $`\theta`$ 积分的结果为 $`O(X^2H^3 Q)`$。所以由 Bessel 不等式，在 (1) 中将 $`R(v)`$ 换为 $`P_t(B)`$ 对应的系数，误差除以 $`v`$ 后的平方和为 $`O(H^3 Q)`$。删去的非单位项也在此界内。

对 $`P_t(B)e(-v\theta/W)`$ 积分。同一分母内，每条弧的 $`u`$ 区间完全相同。因 $`v\equiv t\bmod W`$，分子相位满足

```math
 e(abt/W-av/(Wq))=e(-adv/q).
```

将 $`a`$ 求和得到 $`c_q(v)`$。跨越周期端点的弧用周期性合并。记 $`z=v/X`$，归一化系数恰为

```math
 \mathfrak S_W(t)
 \sum_{\substack{q\le Q\\(q,W)=1}}
 \frac{\mu^2(q)c_q(v)}{\varphi(q)^2}
 \frac1z\int_{|u|\le N/(3qQ)} F(u)^2e(-zu)\,du .\qquad (4)
```

其中 $`\mathfrak S_W(t)=W|I_t|/\varphi(W)^2`$。把积分补到全线后，末因子为 $`(g*g)(z)/z=1`$。再把分母和补全即得 $`\mathfrak S(v)`$，因为 $`W`$ 内外的欧拉因子恰好各算一次。

## 4. 补尾不需要约数个数的逐点上界

由 $`F`$ 的衰减，(4) 与完整级数之差的绝对值至多为常数乘

```math
 T(v)=\mathfrak S_W(t)\sum_{(q,W)=1}
 \frac{\mu^2(q)|c_q(v)|}{\varphi(q)^2}\min(1,q/Q).
```

先去掉最小值因子。欧拉乘积在整除 $`v`$ 的素数上给 $`(1-1/p)^{-1}`$，在其余素数上至多给 $`1+1/(p-1)^2`$，包括 $`W`$ 内的因子。因此 $`T(v)\ll h`$。

对总和写 $`l=(q,v),\ b=q/l`$，则平方自由项的 $`|c_q(v)|=\varphi(l)`$。因 $`(l,W)=1`$，满足 $`l\mid v`$ 的项数至多为 $`2N/l+1`$。放宽其余条件得到

```math
 \frac1N\sum_v T(v)
 \ll h\sum_{l\le3X,\ b\ge1}
 \frac{1/l+1/N}{\varphi(l)\varphi(b)^2}\min(1,lb/Q)
 \ll h\left(\frac{(1+\log Q)^2}Q+\frac HN\right).
```

为核对最后一步，$`1/N`$ 项只用 $`\sum_{l\le3X}1/\varphi(l)\ll H`$ 和收敛的 $`b`$ 和。对 $`1/l`$ 项按 $`l\asymp L,b\asymp B`$ 二进分段，每块至多 $`O(\min(1,LB/Q)/(LB))`$。这是因为 $`\sum_{m\le x}(m/\varphi(m))^j\ll_j x`$ 对 $`j=1,2`$ 成立，将素数因子写为 $`1+O_j(1/p)`$ 并展开，平均后由收敛乘积控制。按 $`LB`$ 求和即得。

用上确界乘一次和得到 $`\sum_v T(v)^2\ll H^3 Q`$。事实上右侧只需 $`O(h^2 Q((1+\log Q)^2+H/Q))`$，在 $`Q\le\sqrt X`$ 时足够。这证明了 (1)。

## 5. 原题的有向误差

写 $`D(v)=R(v)/v-\mathfrak S(v)`$。由 [001](001-multiples-of-six.md)、004 和 [003](003-energy.md) 的逐点上界，一致有

```math
 J(n)/n=\mathfrak S(n)-[K_c]+D(n)-AD+o(1),
 \qquad \mathfrak S(n)-[K_c]\ge-o(1).
```

这里 $`AD`$ 取题面长度的二次幂对称平均。换回题面素数截断只需 $`O(X^{-1/2}H^2)`$，移位归一化由 $`v`$ 换成 $`n`$ 也可吸收。按 $`L_n`$ 的两个可能值分组。每个固定平移把原剩余类单射到另一个剩余类，且像落在 (1) 的区间内。用 Jensen 得到

```math
 \sum_{\substack{X< n\le2X\\n\equiv a\bmod W}}|D(n)-AD|^2\ll H^3\sqrt N .
 \qquad (5)
```

违反原题必有 $`D(n)-AD< -1/2304`$，即得开头的例外数界。在 $`W`$ 含全部 $`p\le c_0 H`$ 且 $`W\mid n`$ 时，由 [129](129-arc-peak.md) 和 [132](132-ratio-edge.md) 的乘积估计，$`\mathfrak S(n)-[K_c]\ge(e^\gamma-3+2\log2)h-O_{c_0}(1)`$。因此该族中连 $`J(n)<0`$ 的项数也至多 $`O_{c_0}(H^3\sqrt N/h^2)`$。对任意含 $`B`$ 项的子集，(5) 还控制 $`D(n)-AD`$ 在其上的绝对值平均，至多为 $`O(H^{3/2} N^{1/4}/\sqrt B)`$。

## 6. 核验范围

[ModSquare.lean](../lean/ModSquare.lean) 使用 [009](009-marks.md) 的环境严格通过，仅标准三公理。BOC.ModSquare.bilinear、perturb 对复向量验证置换配对及其扰动界，merge 验证合并各行的损失，core 验证区间间距，phase 验证相位的整数恒等式，count 验证平方和到计数的推论。特征及傅里叶分析和 (1)–(5) 仍是纸面推导。这里没有证明任一指定偶数都避开例外集。
