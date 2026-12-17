# 631 · 初段与真素端的混合项及联合平方中的未知均值

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightSittella.lean)

沿用 [630](630-height-sunangel.md) 的 $`T_v,E_v,b_v`$ 和 [628](628-height-goldcrest.md) 的 $`U`$。令 $`O_v`$ 为区间 $`1\le x< v`$ 中奇数的指示，在整数线上写

```math
 P_v(x)=HB(x)U(v-x),\quad L_v=\sum_x P_v(x),\quad
 A f(x)=\frac1m\sum_{0\le i< m}f(x+is),\quad m=\lfloor H^6\rfloor .
```

这里 $`P_v`$ 是位置权，$`P`$ 仍指素数对数权。步长 $`s`$ 是任一带符号幂移位。所有误差对实际和数一致。

## 1. 一端不动时的混合项

**纸面结论。** 取 $`D`$ 为恒等或 $`A`$。有

```math
 \boxed{\langle DP_v,AT_v\rangle=2b_v L_v+O(XVh).} \qquad (1)
```

事实上 $`L_v\ll XHVh`$ 由 [575 第 3 节](575-height-auklet.md) 得到，最大值 $`O(H^2)`$。平移是等距，取平均不增二范数。因而

```math
 \|DP_v\|_2^2\ll XH^3Vh,\qquad
 \|AE_v\|_2^2\ll XVh/H^3 .
```

第二式由 630 式 (1)。相乘开方是 $`O(XVh)=o(X)`$，对第一端换成任何实际和数也成立。剩下 $`2b_v\langle DP_v,AO_v\rangle`$。步长为偶数，$`P_v`$ 只在奇数上取非零值。把两边的移位作差，仅距端点 $`m|s|`$ 内可能变化，含系数费用 $`O((1+m|s|)H^4)`$，远小于 $`XVh`$。

## 2. 未知量在常数方向上

同理 $`\|AT_v\|^2=2vb_v^2+o(X)`$，因为 $`\|2b_v O_v\|^2=2vb_v^2`$ 且 $`b_v\ll HVh`$。展开得到

```math
 \boxed{\|A(P_v-T_v)\|^2
 =\left(\|AP_v\|^2-\frac{2L_v^2}v\right)
  +\frac2v(L_v-vb_v)^2+o(X).} \qquad (2)
```

第一括号等于 $`\|AP_v-(2L_v/v)O_v\|^2+o(X)`$，端点同上。因此它有下界，未得到上界。第二项即使精确知道，也不能区分两个相反的偏差。

再把 [626 式 (4)](626-height-grosbeak.md) 和 575 式 (2) 代回。记 $`S_v=v\mathfrak S(v)`$，有

```math
 L_v-vb_v=S_v-(P*P)(v)-S_vk_X+o(X).
```

所以若以 $`\mathcal D_n`$ 表示中心减移位平均，所需方向为

```math
 \mathcal D_n(L_v-vb_v+S_vk_X)
 \le n(\mathfrak S(n)-a_0(n)+1/2304)
```

这一充分条件依 [576 第 3 节](576-height-fantail.md) 留了余量。不能在这里略去 $`k_X`$。也可先对 $`P_v-T_v`$ 做 $`\mathcal D_n`$ 再取平滑平方。各 $`O_v`$ 都可换为 $`O_n`$，因为 $`|v-n|\ll\sqrt X`$，误差支持长度 $`O(\sqrt X+m|s|)`$，所有系数绝对和至多二。此时常数项为 $`2(\mathcal D_n(L_v-vb_v))^2/n`$，仍丢失正负。

**下一步。** 先改初段目标使 $`k_X`$ 从设计中消失。用同一真实长素数和另一个可展开的粗数位置逐步算四根密度，再检验哪些项在归一化后仍含真素数对。

Lean 核尺度、混合项展开、投影和符号。平均估计与解析归约为纸面证明。
