# 120 · 用倒数权配对真实移位的两端

2026-12-14 · [题面](../README.md) · [移位平均](108-split-spectrum.md) · [加权筛](116-shift-basis.md) · [中心矩阵](117-center-model.md) · [Lean](../lean/Reciprocal.lean)

记 $`H=\log n,\ h=\log H,\ Q=Q_n,\ L=L_n`$。对 $`x,y\in P_n`$，令 $`D_{xy}=H\,\mathbb E_s\mathbf1_{x+y=n+s}`$，其中 $`s=\pm 2^j,\ 1\le j\le L`$ 等权。沿用 116 的单位类正交函数 $`e_d`$，$`J_{xd}=u_xe_d(x)`$，$`u_x=(\log x)/\sqrt{nH}`$。对所有充分大的偶数和任意两组复系数，有纸面结论

```math
 \sum_{x,y\in P_n}D_{xy}|(Ja)_x|\,|(Jb)_y|
 \ll\|a\|_2\|b\|_2,\qquad \|J^*DJ\|\ll1 .\qquad (1)
```

绝对值在每端求完线性组合之后取。第 116 篇估计 $`\|DJa\|^2`$ 用了额外的 $`F_3(d)`$。这里利用两端都在同一个子空间里，省去了这个权。

## 1. 对调两个类

固定 $`s`$，记 $`c=n+s`$。在 $`p\le Q`$ 且 $`p\nmid n(n+s)(n-s)`$ 时，令 $`m=p-2`$。在允许的 $`x\not\equiv 0,c\bmod p`$ 中，$`n,s`$ 是两个不同的类，变换 $`x\mapsto c-x`$ 恰好对调它们。取

```math
 \beta_p(n)=\frac m{m+1},\qquad
 \beta_p(s)=\frac{m+1}m,\qquad
 \beta_p(x)=1\quad\text{在其余类上}.
```

所有例外素数均取 1。于是 $`\beta(x)=\prod_{p\le Q}\beta_p(x)`$ 满足 $`\beta(x)\beta(c-x)=1`$。

固定其余坐标。令 $`f=\sum_d a_d e_d`$，其中 $`d\le Q`$ 平方自由且与 $`n`$ 互素。函数 $`|f|^2`$ 在单位类上只取两个值，命中 $`n`$ 时为 $`A`$，否则为 $`B`$。允许类上的加权均值为

```math
 \frac{mA/(m+1)+(m-2+(m+1)/m)B}{m}
 =\frac{A+m(1+m^{-3})B}{m+1}
 \le (1+m^{-3})\frac{A+mB}{m+1}.
```

右端分式是单位类均值，各素数的损失乘积有界。若 $`p\mid n`$，函数与该坐标无关。若 $`p\mid n+s`$，所有单位类都允许。若 $`p\nmid n`$ 且 $`p\mid n-s`$，删掉一个单位类，均值损失至多

```math
 \frac{p-1}{p-2}=(1-1/p)^{-1}\left(1+\frac1{p(p-2)}\right).
```

逐坐标应用这些比较，再用正交性。在均匀剩余类的乘积空间上，令 $`E`$ 表示每个 $`p\le Q`$ 都避开 $`0,c`$。由于 $`\Pr(E)\le\prod_{p\le Q}(1-1/p)^2\prod_{p\le Q,\ p\mid c}(1-1/p)^{-1}`$，得到

```math
 \mathbb E\,\mathbf1_E\beta |f|^2\ll h^{-2}T(s)\|a\|_2^2,\qquad
 T(s)=\prod_{p\le Q,\ p\mid (n+s)(n-s)}(1-1/p)^{-1}.\qquad (2)
```

两个例外集合在奇素数上不相交。按 [108 式 (3)](108-split-spectrum.md) 预置旧根 $`0,2n`$，新根取 $`n+s`$，故 $`\mathbb E_s T(s)\ll1`$。

## 2. 从完整周期回到实配对

用 116 第 2 节，根为 $`0,c`$，取 $`z=n^{1/100}`$。记该处非负小筛为 $`J_0`$，大筛为 $`(U/L_*)^2`$，后者在完整周期上均值为 $`1/L_*\ll(h/H)^2`$。令 $`R`$ 为不小于 $`h^2`$ 的最小偶数。

展开 $`\prod(1+(\beta_p-1))`$，只留次数至多 $`R`$ 的部分 $`P_R`$。由 $`\sum\|\beta_p-1\|_\infty\ll\log h`$，有

```math
 |\beta-P_R|\le\sum_{j>R}\frac{(C\log h)^j}{j!}
 \le\epsilon=\exp(-c_0 h^2\log h)
```

其中 $`c_0>0`$ 足够小。在全部整数上用 $`(P_R+\epsilon)J_0(U/L_*)^2|f|^2`$ 作非负上界。展开后周期至多 $`z^2Q^{2R+2}`$，筛与权合计至多 $`O(z^2(1+Q)^{2R+2})`$ 项，局部乘积有界。因 $`\sup |f|^2\le Q(\sum|a_d|)^2\le Q^2\|a\|^2`$，将区间平均换成完整平均的误差为 $`n^{-1+o(1)}z^4\|a\|^2`$。

先在完整平均中取出大筛因子 $`1/L_*`$。这时 $`P_R+\epsilon`$ 介于 $`\beta`$ 与 $`\beta+2\epsilon`$ 之间，且 $`\|\beta\|_\infty\le h^{O(1)}`$。由 116 的二项式余项，$`\mathbb E(J_0-\mathbf1_E)\le\exp(-c_1 h^2\log h)`$。两次换回的误差都可吸收。代入 (2) 得

```math
 \frac{H^2}n\sum_{x,c-x\in P_n}\beta(x)|f(x)|^2
 \ll T(s)\|a\|_2^2.\qquad (3)
```

在配对上给一端放 $`\beta^{1/2}`$，另一端放其倒数。对两端分别用 (3)，乘上 $`u_xu_y\le H/n`$ 的界，再平均即得 (1)。

## 3. 核验范围

[Reciprocal.lean](../lean/Reciprocal.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.Reciprocal.balance、cost、exceptional 核验局部均值和例外因子，paired、majorant 核验倒数权不等式和截断上界。筛法与算子结论为纸面证明，无需子群指数和定理。

取两端都是分母 1 只给出 $`[D]\ll1`$。题面要求的有向差还要比较 $`[D]`$ 与移位主弧和中心误差。下一步检验移位主弧对高分母的作用，以及真实配对能继承哪些限制。
