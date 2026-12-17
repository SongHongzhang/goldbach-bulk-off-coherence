# 657 · 用覆盖同余同时消去所有移位，算出临界秩的次项

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightCoquette.lean)

沿用 [656](656-height-guan.md) 的有序半径和 $`G_{PR}(m)`$ 与 [653](653-height-murrelet.md) 的归一化 $`\lambda`$。记 $`Z_0=\log z`$。对所有实际中心和任意固定 $`C'>0`$，一致地有

```math
 \boxed{\lambda G_{PR}(m)
 =\frac m{2n}(H+1/V)(H-Z_0)+o(1)
 \quad(0\le m\le C'nVh/H).} \qquad (1)
```

不是只求相对误差。即使主项达到 $`HV`$，也要保留 $`1/V`$ 和 $`Z_0`$ 两项。

## 1. 同一批位置同时逼近两个极端

从 [Brier 数的覆盖同余，INTEGERS 21A 第 3 页](https://math.colgate.edu/~integers/graham12/graham12.pdf#page=3) 取所列剩余及模数的奇部

```math
 A=3316923598096294713661,\qquad M=1885107369798300628981297352055 .
```

直接核得 $`(A,M)=1`$，$`2^{720}\equiv1\bmod M`$。对 $`0\le j< 720`$ 逐项算得 $`(A\pm2^j,M)>1`$，因此对所有非负 $`j`$ 成立。Lean 中负号用 $`(M-1)2^j`$ 代替。于是只要 $`x\equiv A\bmod M`$，充分大时全部 $`B(x+s)`$ 都为零。此处把 $`x`$ 限在 $`(2X,3X)`$，移位后不会绕回，越界仍补零。

取素数 $`z< q\le z\exp(Z_0/h^2)`$，素数 $`2X/q< p< 3X/q`$，要求 $`p\equiv A/q\bmod M`$。固定模数素数定理给出此类 $`x=pq`$ 的总数

```math
 (1+o(1))\frac X{\varphi(M)H}
 \sum_q\frac1q\sim\frac X{\varphi(M)Hh^2}.
```

这里 $`q>z`$ 最终不整除模数。倒数和也可对 $`q`$ 用素数定理分部求和，积分为 $`\log(1+1/h^2)`$，端项为 $`O(1/Z_0)`$。因 $`V\asymp1/Z_0`$，位置数超过所需的整个范围。

这些位置有 $`B(x)=\log p=H-Z_0+O(1+Z_0/h^2)`$，$`\delta(x)=-B(x)`$。对每个实际中心，$`n-x`$ 上两指示皆为零。按 [652](652-height-lyrebird.md)，

```math
 a_{xP}-a_{xR}=\frac L{H_0^2}(H+1/V)B(x)+O(1).
```

取任意 $`m`$ 个这样的位置，按最优排序只能增加总差。归一化后误差为 $`O(Vh(1+Z_0/h^2)+H^2/L)=o(1)`$，得到下界。

## 2. 两枚大素因子会不会超过这一精度

记 $`D(x)`$ 为 $`x`$ 有至少两枚不同素因子大于 $`Y`$ 的指示，仍只在有效区间计。按 [575 第 2 节](575-height-auklet.md) 的参数，记 $`U_0=C h Z_0`$，$`Y=\sqrt X e^{-U_0}`$。写 $`x=tpq`$，则 $`t\le3e^{2U_0}`$，$`Y< p\le3X/Y`$，另一个素数 $`q`$ 有 $`O(X/(tpH))`$ 个选择，因为非空时上端大于 $`Y`$。故

```math
 \sum_x D(x)\ll X U_0^2/H^2,\qquad
 Z_0 U_0^2/H=O(h^{-4}).
```

当 $`D=0`$ 且 $`B>0`$ 时，唯一被计的大素因子有大于 $`z`$ 的余因子。总有

```math
 B(x)\le H-Z_0+\log3+Z_0D(x).
```

因两项皆非负，$`|\delta(x)|`$ 也有同一上界，只要把 $`D(x)`$ 换成 $`D(x)+\mathbb A_s D(x+s)`$。后一项全群求和不增量级。由 652，任意 $`P`$ 类半径至多 $`c+4u+LH|\delta|/H_0^2+1`$，任意 $`R`$ 类半径至少 $`c+4u-L|\delta|/(VH_0^2)-1`$。分别取最有利的 $`m`$ 个位置，例外给归一化带来的增量至多

```math
 O\left((H+1/V)Z_0 U_0^2/H^2\right)=o(1).
```

连同端点常数和取整即得 (1)。

## 3. 二次幂中心的临界窗口

取 $`n=X`$，记 $`m_X`$ 同 [638](638-height-shrikelet.md)，$`t_n`$ 同 [650](650-height-longtail.md)。设

```math
 m_*=\frac{n(2\beta m_X-t_n)}{(H+1/V)(H-Z_0)},\qquad
 m=\left\lfloor m_*+\gamma n/H^2\right\rfloor
```

其中 $`\gamma`$ 为任意固定实数。由 653 第 1 节，$`\lambda b_R=\beta m_X-t_n/2+o(1)`$，$`b_P< 0`$，故 656 式 (1) 给出

```math
 \boxed{\lambda E_{2m}=\max\{0,-J(n)/n-1/2304,-\gamma/2\}+o(1).} \qquad (2)
```

这算清了人为秩限制在常数精度上的代价。若 $`\gamma\ge0`$，仍必须另证真实总差的方向。对其他中心，若两类净额反过来，(1) 未给出反向 $`G_{RP}`$。下一步检验反向的大半径位置是否稀少，尤其区分零延拓和真实素数端。

Lean 严格核周期表及所有非负指数的两种同余、代数与绝对值界。素数计数、尾部和费用归约为纸面。
