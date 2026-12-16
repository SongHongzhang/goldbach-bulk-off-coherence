# 294 · 全周期合并与固定尺度的局部值上界

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisGrid.lean)

[293](293-axis-coll.md) 需要在每个固定移位比例下找一处列相关。现在使用全部正向移位，改变重数并加入一块共享指标，得到一次矩阵上界。以下沿用该篇的 $`H=fH_0`$、$`d=\deg H`$、$`a=Nr_n+v+m`$、$`b=d-a`$，其中 $`b`$ 可为负。

## 1. 让每个相交根只算一次

取最小的 $`M=2^\ell-1>8n`$，故 $`M\asymp n`$。用本原 $`M`$ 次单位根 $`\theta`$ 构造 290 的多项式。先在分圆域上工作。将整数位置放在 $`G=\mathbb Z/M\mathbb Z`$，置

```math
 U=\bigcup_{j=1}^L(P-2^j),\qquad
 W(Y)=\prod_{x\in U}(Y-\theta^{x-n/2}).
```

这次可用全部素数，重叠处只放一个因子。由 293 第 3 节，$`|U|\gg n`$，因为其中已含该篇去掉中心命中后的并集。取一个参数环

```math
 E=K[Z]/(Z^M-1),\qquad K=\mathbb Q(\theta).
```

将以下映射在 $`X,Z`$ 的标准幂基展开成 $`K`$ 上的矩阵 $`T`$。

```math
 E[X]_{< a}\longrightarrow E[X]/(H),
 \qquad A\longmapsto W(ZX)A\bmod H .
```

$`H`$ 取首一代表，故各项都是代数整数。令 $`T_+=T\oplus(I_m\otimes I_{|U|})`$。其中直积的坐标是 $`P\times U`$。

## 2. 局部值精确等于秩

对 $`Z=\theta^s`$，$`s\in G`$，分块后模多项式与乘子的公因式次数恰为

```math
 g_s=\sum_{p\in P}{\bf1}_{p+s\in U},\qquad
 0\le g_s\le m,\qquad \sum_{s\in G}g_s=m|U| .
```

第一式用到 $`f\mid H`$ 和 $`W`$ 无重根，零根没有贡献。末式只用平移双射，保留全部自比较。[293 式 (1)](293-axis-coll.md) 给出块秩 $`\min(a,d-g_s)`$。

在任一二进处模极大理想约化，$`Z^M-1`$ 仍可分，因为 $`M`$ 为奇数，全部单位根仍互异。原先的各重数和相交次数不变。同一计算给出相同的秩。因此 $`T_+`$ 每个非零局部初等因子都是单位。将两腿放在距离 1，取尺度 1，记 $`V_2`$ 为局部泛函的指数。按 12 月 14 日稿的[矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，

```math
 \boxed{V_2(T_+)=\sum_{s\in G}\min(a+g_s,d).} \qquad (1)
```

这里没有把先取最大公因式与任意约化交换。只在明确写出根的重数后用奇阶单位根的互异性。

## 3. 只需一个上界

若 $`b\le0`$，(1) 等于 $`Md\le Ma`$。若 $`b>0`$，则

```math
 |U|\min(b,m)
 \ \le\ V_2(T_+)-Ma
 =\sum_{s\in G}\min(b,g_s)
 \ \le\ Mb .
```

左端由 $`m\min(b,g_s)\ge g_s\min(b,m)`$ 求和得到。因 $`|U|\gg n`$，对固定 $`D`$，[290 式 (5)](290-axis-jet.md) 等价于逐大偶数的

```math
 \boxed{V_2(T_+)\le Ma+o(Mm).} \qquad (2)
```

即使 $`a/m`$ 无界也不能把误差放宽到 $`o(Ma)`$。由 (2) 回到原题还须按 290 第 4 节选定有余量的门槛和固定截点。以上没有给出 (2) 的独立证明。

直接用几何泛函作上界，得到的就是同一个秩。一个更具体的问题是能否让 $`T`$ 和直积指标**共用** $`Ma`$ 个传输坐标。分开时，$`T`$ 的输入已有 $`Ma`$ 维，再为直积单独付费会多出 $`m|U|\asymp Mm`$。下一步把这些坐标的冲突写成多项式插值条件，检验哪些约束可以同时满足。

[AxisGrid.lean](../lean/AxisGrid.lean) 严格验证八条有限声明，限标准三公理子集，包括循环群重合总数、逐块秩的数值合并、总量上下界和误差传递。矩阵与局部值计算及整体归约为纸面证明，原题未证。
