# 504 · 单一平衡可把真实过线的比较推到线下

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightTrogon.lean)

沿 [503](503-height-jacamar.md) 的稀疏好对，仍用题面实际主弧。写 $`G=x+iy`$，在 $`B=0`$ 的单位相位上定义

```math
 \Phi(G)=x-\log\cos y,\qquad
 r_n=\log\frac{\mathfrak S(n)}{a(n)+A_n\mathfrak S(v)-1/2304}.
```

这里 $`|G|\le\rho\to\log(3/2)< 1/2`$，分母最终为正。将 [484 式 (3)](484-height-lorikeet.md) 的左侧用 $`n\Re F(z)`$ 测试，测试余量除以 $`s`$ 为

```math
 \boxed{\frac ns\Re F(z)-a(n)+1/2304
 =\mathfrak S(n)\big(\exp(-\Phi(G))-\exp(-r_n)\big)
 +O(H^{-1/12}).} \qquad (1)
```

因此偏离分界 $`\Phi(G)=r_n`$ 超过充分大常数倍的 $`H^{-1/12}/h`$ 时，较小者一侧通过，较大者一侧失败。临界带内不判号。极限分界为

```math
 r_n\longrightarrow -\log\alpha,\qquad
 \alpha=e^{-\gamma}(3-2\log 2)=0.90603033\ldots .
```

## 1. 真实主弧与移位项

按 [008 第 1 至 3 节](008-divisors.md)，归一中心主弧与完整奇异级数的比是素因子独立选取的乘积在 $`Q(n)`$ 以内的概率加 $`o(1)`$。把素因子集与所有不超过 $`H`$ 的素数比较，两集合的对称差倒数和趋零。事实上 [502](502-height-hornbill.md) 删除的倒数和趋零，$`Z`$ 到 $`H`$ 间的全部倒数和也趋零，整除中心且超过 $`H`$ 的素数只贡献 $`O(1/\log H)`$。所以这个比趋于 $`\alpha`$，对 $`W`$ 的倍数一致。再由 [004 第 1 节](004-truncation.md) 的移位平均，

```math
 a(n)+A_n\mathfrak S(v)=a_0(n)+o(1)=(\alpha+o(1))\mathfrak S(n).
```

这给出 $`r_n`$ 的极限。保留它的实际值可避开用极限替代时精度不足的问题。

由 503 式 (1) 及该篇对 $`A,L`$ 的估计，代入 $`B=0`$，用 $`n/s\le H^{1/4}`$，得到 (1)。指数函数在这里的有界区间上导数绝对值有正下界。再用 $`\mathfrak S(n)\asymp h`$ 即得临界带宽。对 [495](495-height-noddy.md) 的好外部符号，把 $`P_v`$ 换回 $`T_v`$ 的误差乘 $`n/s`$ 后仅为 $`O(H^{-3/4})`$。

## 2. 极端相位均能达到

有 $`-\rho\le\Phi(G)\le\rho`$。下界显然，上界用

```math
 -\log\cos y\le-\log(1-y^2/2)\le y^2
 \le(\rho-x)(\rho+x)\le\rho-x.
```

由 503 第 4 节，可在单位圆上实现 $`G`$ 为 $`[-\rho,\rho]`$ 内任意实数。因此余量再除以 $`\mathfrak S(n)`$，最小、最大和双平衡 $`G=0`$ 的值依次趋于

```math
 \frac23-\alpha< 0,\qquad
 \frac32-\alpha>0,\qquad
 1-\alpha>0.
```

双平衡读数与 $`F(0)`$ 差 $`O(H^{-3/5})`$，而 [485 第 1 节](485-height-bustard.md) 的端点代价为 $`o(s)`$。所以真实差确实通过，余量为 $`(1-\alpha+o(1))s\mathfrak S(n)`$。同一个步长若用 $`G=\rho`$ 的单平衡读数，测试就会失败。误判属于这种读数方法，不是原命题的反例。

另一种单条件 $`B-G=0`$ 已能保住这族的主方向，但留下 $`-L(\exp G-1)`$，在 $`G=\rho`$ 处仍有与 $`\eta`$ 同阶的误差。下一步允许按两表重新选择一个线性约束，检验能否同时消去中心和移位的预算级偏差。

Lean 核验带分母的转移、对数判据、圆盘边界及有限余量。主弧、解析估计与渐近为纸面证明。
