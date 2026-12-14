# 085 · 在固定双窗上检出负值

2026-12-14 · [题面](../README.md) · [Lean](../lean/GramGate.lean)

沿用 [084](084-shift-projection.md) 第 4 节，令 $`X=A+e`$。若内窗 $`[-L,L]`$ 有一点满足 $`X(v_*)\le-\tau`$，其中 $`\tau=1/(2h)`$，则 [079](079-band-gram.md) 在双窗 $`[-2L,2L]`$ 的均匀概率下有一个负方向。下面给出事先固定的频率表。对 [078](078-phase-erase.md) 的原始零点配对，总次数为 $`O(h)`$，矩阵维数至多

```math
 \exp\big(O_\epsilon(h^{3\epsilon/14})\big).
```

这里 $`0<\epsilon\le1`$ 和相应的固定幂参数按 [066](066-conductor-gap.md) 选取。改变参数会改变允许的步长范围。次数指各轴最高指数之和，和实频率的大小无关。

## 1. 配对与频率表

在每个特征块中把第二个零点写成 $`\bar\sigma`$，频率成为 $`t_\rho-t_\sigma`$，其中 $`t_\rho=\Im\rho`$。可从同块全部高度减去同一个锚点。把非零的平移后高度按绝对值去重得 $`\gamma_j`$。略去常数项，记未合并配对的系数绝对值总和为 $`W`$，按两端所用的轴分别累计为 $`W_j`$，重复出现就计两次，零端不计。

各轴选整数 $`N_j\ge1`$，再取整数 $`m\ge1`$。矩阵取频率

```math
 \sum_j a_j\gamma_j+b\frac{\pi}{3L},
 \qquad 0\le a_j< N_j,\quad 0\le b\le m
```

的全部不同值，指标为整数。平移全部频率不改变矩阵。以下给出一个依赖见证点的向量，矩阵本身不依赖该点。

## 2. 正系数控制每个轴

令 $`u=v-v_*`$，$`x=\pi u/(3L)`$。双窗变为 $`J=[-\pi/3,\pi/3]\subset I\subset[-\pi,\pi]`$，这里 $`I`$ 表示变换后的整个双窗。取

```math
 \begin{aligned}
 \theta_j&=\pi/(N_j+1),\quad \delta_j=1-\cos\theta_j,\\[3pt]
 p_j(y)&=\sum_{a=1}^{N_j}\sin(a\theta_j)e^{iay},\\[3pt]
 R&=\prod_j p_j(\gamma_j u),\qquad
 Q=R\left(\frac{1+e^{ix}}2\right)^m,\\[3pt]
 T(x)&=(1-2|x|/(3\pi))_+,\qquad
 D_Q=\int_{\mathbb R}T|Q|^2\,dx>0 .
 \end{aligned}
```

把每轴首项指数移回零只改变单位模因子。三角核是区间指示函数与其反射的卷积乘正常数，故每个实频率的积分变换非负。正弦递推给出

```math
 2(\cos y-\cos\theta_j)p_j(y)
 =\sin\theta_j(1+e^{i(N_j+1)y}).
```

乘上共轭多项式和其余因子的模平方，右边每个指数项系数非负。对三角核积分得到

```math
 \int T(1-\cos(\gamma_j u))|Q|^2\,dx\le\delta_j D_Q .
```

这一步允许任意频率关系。时间因子的系数为 $`2^{-m}\binom mb`$，和为一，平方和至少为 $`1/(m+1)`$。只保留其模平方中的对角项即得 $`\int T|R|^2\le(m+1)D_Q`$。在核支撑内且在 $`J`$ 外，$`\cos^2(x/2)\le3/4`$，故

```math
 \int_{J^c} T|Q|^2\,dx\le\eta D_Q,\qquad
 \eta=(m+1)(3/4)^m,\qquad
 \int_I |Q|^2\,dx\ge(1-\eta)D_Q .
```

## 3. 回到均匀积分

中心区间上模平方为偶函数，每个相位的正弦部分积分为零。由弦长三角不等式，

```math
 1-\cos(y-z)\le2(1-\cos y)+2(1-\cos z).
```

中心区间上 $`1\le9T/7`$，其余双窗上 $`1\le3T`$，外围函数变化至多 $`2W`$。合并有

```math
 \int_I X(v)|Q|^2\,dx
 \le D_Q\left[-\tau(1-\eta)+\frac{18}7\sum_j W_j\delta_j+6W\eta\right].
```

均匀概率只多一个正因子。取 $`m=\lceil 12\log h\rceil`$，则 $`W=O(h)`$ 时外围项为 $`o(1/h)`$。

## 4. 用密度估计分配长度

令 $`w_\rho=H(1-\Re\rho)`$。由 066 第 2 节，$`w_\rho\le s`$ 的个数至多为常数乘 $`e^{\epsilon s/14}`$，所以按单位区间求和有 $`\sum_\rho e^{-w_\rho/3}\ll1`$。由 Beta 积分绝对界、$`S\ll h`$ 及另一端权和有界，

```math
 W_j\ll h\sum_{\rho\mapsto j} e^{-w_\rho},\qquad
 \sum_j W_j^{1/3}\ll h^{1/3}.
```

取 $`N_j=\max(1,\lceil K h^{2/3} W_j^{1/3}\rceil)`$。于是

```math
 \sum_j(N_j-1)\ll Kh,\qquad
 \sum_j W_j\delta_j\le\frac{\pi^2}{2K^2 h^{4/3}}\sum_j W_j^{1/3}
 \ll K^{-2}/h .
```

固定充分大的 $`K`$ 即得严格负值。再由 $`\lceil z\rceil\le1+z`$ 及乘积展开，

```math
 \sum_j\log N_j
 \le \sum_\rho\log(1+C_K h e^{-w_\rho/3}).
```

在 $`w_\rho=3\log h`$ 两侧按距离分单位区间。左侧第 $`l`$ 层的贡献为 $`O_K(h^{3\epsilon/14}(1+l)e^{-l\epsilon/14})`$，右侧为 $`O_K(h^{3\epsilon/14}e^{-l(1/3-\epsilon/14)})`$。两侧求和再计入时间轴即得开头的维数界。

Lean 4.36.0 严格通过 BOC.GramGate.diagonal 和 BOC.GramGate.pair，仅标准三公理。分别覆盖系数平方和及双端余弦不等式。其余推导为纸面结果。尚未找到无界尺度上的真实负方向，也未从数列平均恢复单点下界。
