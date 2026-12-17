# 678 · 两点交换的矩与双侧差分的偏差方向

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightApapane.lean)

用 [677](677-height-palila.md) 的记号。令 $`S=\mathfrak S(n)`$，$`x_{it}=\Delta_{it}/L`$，所以 $`|x_{it}|\le4`$。对每个固定整数 $`r\ge2`$，有

```math
 \boxed{\sum_{i< t}(-x_{it})_+^r\asymp_r m^2 S V/H,\qquad
 \sum_{i< t}(x_{it})_+^r\ll_r m^2 V/H.} \qquad (1)
```

这里 $`V`$ 恢复为小筛密度。大奇异级数中心上，负向交换控制三阶矩。符号决定双侧差分可否用作上界。

## 1. 保留正负两个方向

记 $`w_i=B(i)-F(i)`$，$`U_i=U(n-i), R_i=R(n-i)`$，其中 $`F`$ 是移位平均。由 [667](667-height-koklass.md)、[668](668-height-kookaburra.md)，

```math
 x_{it}=\frac{2(w_i-w_t)}{H_0^2}
 \big(H(U_t-U_i)-(R_t-R_i)/V\big)+O(1/L).
```

只估上界时，粗数项幅度 $`O(1/(HV))`$，支撑至多 $`O(m^2 V)`$，故它的 $`r`$ 次绝对和为 $`o(m^2 V/H)`$，用到 $`HV^2\to\infty`$。舍入更小。

素数项按 $`U_t=1,U_i=0`$ 定向，每对至多一次。正部只需 $`B(i)+F(t)`$，负部只需 $`B(t)+F(i)`$。把 $`r-1`$ 次权用 $`O(H^{r-1})`$ 估计，其余一次用

```math
 \sum_i (B(i)+F(i))\ll mHV,\quad
 \sum_t U_t\ll m/H,\quad
 \sum_t U_t B(t)\ll m S V,\quad
 \sum_t U_t F(t)\ll m V.
```

第一式由全群粗数上界和平移，第三式见 [671 第 3 节](671-height-wrybill.md)。最后一式逐步换元，和数为 $`n+s`$，用 [575](575-height-auklet.md) 的粗数与素数计数，再用 [004](004-truncation.md) 的移位奇异级数平均界。由此得到 (1) 两个上界。

下界直接选取 671 第 3 节给出的 $`\gg m S V/H`$ 个 $`k_i>(1+c)L`$ 的位置，另一位置任取偶数。由于偶行偶列偏差均零，$`x_{it}=-k_i/L< -1-c`$。这同时说明有一批交换的绝对值严格超过一。

## 2. 两种差分

设 $`0<s\le1`$，允许依赖中心。记

```math
 Y=\lambda e_2'(1)/m,\qquad
 Y_+(s)=\frac{\lambda L}{ms}e_2(e^{s/L}),\qquad
 Y_0(s)=\frac{\lambda L}{2ms}
 (e_2(e^{s/L})-e_2(e^{-s/L})).
```

则一致有

```math
 \boxed{Y-Y_+(s)\asymp sSHV,\qquad
 |Y_0(s)-Y|\ll s^2SHV.} \qquad (2)
```

且存在绝对常数 $`S_0`$，当 $`S\ge S_0`$ 时

```math
 \boxed{Y_0(s)-Y\asymp s^2SHV>0.} \qquad (3)
```

事实上乘去 $`\lambda L/m`$ 后，第一差逐对为 $`(e^{sx}-1-sx)/s\asymp sx^2`$。第二差逐对为 $`-(\sinh(sx)-sx)/s`$，符号与 $`x`$ 相反，绝对值与 $`s^2|x|^3`$ 同阶。两种比较都在 $`|sx|\le4`$ 上一致，直接由 Taylor 余项得到。代入 (1) 即证，特别是第二差的正贡献下界含 $`S`$，负贡献上界不含 $`S`$。

对 $`S\ge S_0`$，双侧差分减预算后给 [677 式 (2)](677-height-palila.md) 的上界。要使偏差趋零，步长需且只需 $`s=o((SHV)^{-1/2})`$。单侧正步给下界，误差为小量的门槛更窄。对有界 $`S`$ 未由此确定双侧差分的方向。

**下一步。** 试在复圆上取等距点，只留下幂次同余一的项。利用 (1) 中严格超过一的负交换，检验固定半径、点数增长时最坏偏差的临界点数及符号。原题所需的有向上界仍未得出。

Lean 核权的分离、正部上界、幂矩、偶端交换、差分符号和合并代数。筛估计和渐近为纸面。
