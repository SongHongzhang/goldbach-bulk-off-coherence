# 753 · 每个最简分母只用一次，整数张量高度差恢复积分

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightRosyPipit.lean)

[752](752-height-longpipit.md) 的每个模数含有多个分母，同一分母可以出现多次。下面只取一个窄窗口内的最简分母，每个分母一份。窗口起点要随之改变。由此得到两张来自同一整数表的张量，其实高度差乘 $`\log n`$ 后直接读出目标。下述一般证明均为纸面。

## 1. 只取最简分母

沿用 752 的 $`H=\log n,Q,\delta,B,\alpha_0`$。设

```math
 \alpha_*=\alpha_0\exp(-\zeta'(2)/\zeta(2)),\qquad
 K=\alpha_* Q,\quad Y=n/K,\quad Z=Y/H^{4+3B}.
```

每个 $`Y< q\le(1+\delta)Y`$ 取一列，$`r`$ 遍历模 $`q`$ 的全部余类，

```math
 V_q(r)=\frac1q\sum_x P(x)c_q(r-x).
```

记 $`E_q(v)=(V_q,R_v V_q)`$。若用平移 $`\tau_v`$ 代替反射，则记为差型，取 $`v=0`$ 或题定步 $`s`$。反射型仍取 $`v=n,n+s`$。记 $`C_v`$ 为各自满足 $`x+y=v`$ 或 $`x-y=v`$ 的加权和，置

```math
 D_v=\frac{C_v}n-\sum_{q\le Q} a_v(q)T(Q/q).
```

则两型均有

```math
 \boxed{\frac{\zeta(2)}{n\delta Y}
 \sum_{Y< q\le(1+\delta)Y}E_q(v)=D_v+o(1).} \qquad (1)
```

### 去重的代价

令 $`B_v(U)`$ 为 752 的投影后内积和，模数区间改为 $`(U,(1+\delta)U]`$，始终删除 $`q\le Z`$。分母 $`q\mid d`$ 的向量是 $`V_q`$ 重复 $`d/q`$ 次再乘 $`q/d`$，反射和平移都保持各块。所以

```math
 B_v(U)=\sum_{U< d\le(1+\delta)U}\sum_{q\mid d,\ q>Z}\frac qd E_q(v),
 \quad
 \sum_{Y< q\le(1+\delta)Y}E_q(v)=\sum_{m\ge1}\frac{\mu(m)}m B_v(Y/m).
```

确实，按 $`d=qh`$ 合并，$`mh=j`$ 时总系数为 $`j^{-1}\sum_{m\mid j}\mu(m)`$。对 $`U\le Y`$ 有 $`|B_v(U)|\ll nUH`$。用 752 第 3 节的大筛估计，每个 $`q`$ 的平方频率和乘 $`O(1/q)`$，而 $`q>Z\gg\sqrt n`$，各倍区的界几何递增。故取 $`M=H^{2+B}`$，$`m>M`$ 的归一总尾为 $`O(H/(\delta M))=o(1)`$。

对 $`m\le M`$ 复用 752 第 2、3 节，代入 $`Y/m,Km`$。差型的截面密度是 $`(n-|x-y|)_+`$，因此距峰顶同样只偏移至多 $`\sqrt n`$。频率和取平方模，反射型的平方改成模方仍给同一个主项。中间段从 $`KmH^{3+B}`$ 到 $`Z`$ 的总误差为

```math
 \ll(H/\delta)(H^{-3-B}+mZ/Y)=o(1)
```

且所有小模数仍限于固定次对数幂，余项一致。因此

```math
 \frac{B_v(Y/m)}{n\delta Y/m}
 =D_v-\sum_{q\ge1}a_v(q) f_{\alpha_*m}(Km/q)+o(1),
```

其中 $`f_a(t)=\langle\Omega_0(t/u)\rangle-[t\ge a]T(t/a)`$。后面的和一致为 $`O(1+\log m)`$。用 752 中 $`\sum_{q\le x}|q a_v(q)|\ll x`$，对 $`t`$ 低于固定小常数用 $`O(t)`$，中间用常数，高于 $`\max(2,\alpha_*m)`$ 用 $`O(m/t)`$。故乘 $`1/m^2`$ 后可先截到固定范围再取极限。对固定 $`m`$，由 752 密度引理及积分公式，此和为

```math
 A_v(K)L_v\left(\log(\alpha_*/\alpha_0)+\log m\right)+o(1).
```

该引理也覆盖 $`v=0`$，此时所有素数都整除零。$`D_v=O(H)`$ 由 Cauchy 和 $`\sum_{q\le Q}1/\varphi(q)\ll\log(2Q)`$，所以其级数补尾可略。由

```math
 \sum\frac{\mu(m)}{m^2}=\frac1{\zeta(2)},\qquad
 \sum\frac{\mu(m)\log m}{m^2}=\frac{\zeta'(2)}{\zeta(2)^2}
```

可见新位置恰消掉额外项，证得 (1)。

## 2. 奇偶分量有多大

以下 $`m`$ 改记带符号步数。令 $`W_{q,s}(r)=(V_q(r)-V_q(r-s))/\sqrt{2m}`$，反射 $`\mathcal R`$ 置换下标为 $`(q,-s,n-r)`$。记 $`W_\pm=(W\pm\mathcal R W)/2`$，$`L=n\delta Y/\zeta(2)`$。则

```math
 \frac{\|W_+\|^2-\|W_-\|^2}{L}=\frac{J(n)}n+o(1),\quad
 \frac{\|W_+\|^2+\|W_-\|^2}{L}=H-\log Q+O(1). \qquad (2)
```

展开第一式的每个移位，得到两份中心和两份负的 $`n+s`$ 反射，故由 (1) 及 [001](001-multiples-of-six.md) 得式。第二式用差型零步减移位平均。素数定理和分部求和给 $`C_0/n=H-1+o(1)`$，非零步对应值一致为 $`O(1)`$，见 [738 第 4 节](738-height-palmcrow.md)。零步时 $`a_0(q)=\mu^2(q)/\varphi(q)`$，至 $`Q`$ 之和为 $`\log Q+O(1)`$，由 [747](747-height-buffpipit.md) 补回二因子。插入 $`T`$ 只花常数量，由 $`1-T(t)\ll1/t`$ 及分段求和。非零步没有奇素因子，故 $`\sum |a_s(q)|`$ 有一致常数界。

另由 [733 第 2 节](733-height-jackdaw.md) 的二点筛，反射型 $`C_v/n\ll \mathfrak S(v)\ll\log H`$，而其小分母项绝对和也为 $`O(\log H)`$。故 $`|J(n)|/n=O(\log H)`$，两个分量的平方都为 $`L(H/2+O(\log H))`$。

## 3. 整数化只要一份很短的取整权

取 $`\delta=H^{-2}`$，$`B=2`$。置 $`b_x=\lfloor H^5P(x)\rfloor`$，作整数组

```math
 Z(q,s,r)=\sum_x b_x(c_q(r-x)-c_q(r-s-x)),\qquad
 Z_\pm= Z\pm\mathcal R Z.
```

这里 $`Z`$ 作为数组取代前面的小分母界。Ramanujan 和为整数，所有坐标只需 $`O(H)`$ 位。对整数张量取全体坐标的实高度 $`h_\infty=\log\|\cdot\|_{\rm F}`$，自然对数。则有

```math
 \boxed{ H\big(h_\infty(Z_-)-h_\infty(Z_+)\big)
 =-J(n)/n+o(1). } \qquad (3)
```

确实，先用 $`b_x/H^5`$ 代替 $`P(x)`$。每个模数中将误差按同余类求和，平方范数至多 $`O(Kn/H^{10})`$，因为每类至多 $`O(K)`$ 个输入。投影为收缩，移位差除过 $`\sqrt{2m}`$ 后的算子范数至多 $`\sqrt2`$。故总误差平方为 $`O(LH^{-8})`$。接着将每块乘 $`q/Y`$，与一相差至多 $`H^{-2}`$，且与反射交换。两个操作对 (2) 的影响均为 $`o(1)`$。所得正负分量恰为 $`Z_\pm/(2H^5Y\sqrt{2m})`$。

令 $`d`$ 为变化后奇部平方减偶部平方再除以两者之和。则

```math
 H d=-J(n)/n+o(1),\qquad
 \frac H2\log\frac{1+d}{1-d}=Hd+O(H|d|^3).
```

这里 $`d=O(\log H/H)`$，故两式给出 (3)。没有分别对两个同向上界作减法。

**还缺的方向。** 只需独立证明 (3) 左边最终至多 $`1/2304`$。两张表通过同一个整数置换取和与差，具有共同的输入和分母。下一步查能否把每个非零取整权降为一，保留同一反射差而不引入常数量级的误差。直接对权差用 Cauchy 未必足够。

Lean 核反演系数、反射、平方差、尺度及传递。有限实验核 16 个窗口的去重和 45,720 个坐标上的两种反射组合。
