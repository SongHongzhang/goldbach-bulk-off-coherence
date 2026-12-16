# 467 · 几何和只保留两项，尺度固定为一

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightKea.lean)

沿用 [465](465-height-potoo.md) 的 $`Q,I_v,R_v,z_y,d_y,H,h`$ 和 [466](466-height-pitta.md) 的 $`r(x)`$。本次不取长几何和，也不把全部共轭另做直和。在 $`I_v`$ 内先要求 $`y(v-y)`$ 没有不超过 $`B=h^6`$ 的素因子，保留位置集记为 $`J_v`$，大小为 $`m`$。这不损失素数对。令

```math
 Y_v=I_{4n-2m}\oplus\mathrm{diag}_{y\in J_v}(1+z_y),
 \qquad U_v=\sum_{y\in J_v}\frac1{r(y)r(v-y)} .
```

$`U_v`$ 在 [466 式 (2)](466-height-pitta.md) 只用固定尺度一，缩进端点的差异至多 $`O(\sqrt n)`$。下文证明一致地有

```math
 \boxed{\begin{aligned}
 U_v&=R_v+o(n/H^2),\\
 4n-m-\exp P_{1,2}(Y_v)&=R_v/2,\\
 2h_\infty(Y_v)&=\log(4n)+R_v/(2n)+o(H^{-2}).
 \end{aligned}} \qquad (1)
```

中式由 [465 第 2 节](465-height-potoo.md) 的整逆立即得到。实高度的难点在于一次嵌入中的误差可以有任一符号，先取对数会产生二阶损失。

## 1. 按分母筛

写 $`X=H^8`$，$`d_y=\gcd(Q,y(v-y))=[r(y),r(v-y)]`$，方括号表示最小公倍数。对 $`1\le d\le X`$ 因子数记为 $`\omega(d)`$。有

```math
 M_d=\#\{y\in J_v:d_y=d\}
 \ll \frac{nh^2}{H^2}\frac{2^{\omega(d)}}{d}. \qquad (2)
```

只需考虑平方自由的 $`d\mid Q`$。按 $`y\bmod d`$ 分类，每个素因子只许零或 $`v`$，所以最多 $`2^{\omega(d)}`$ 类。写 $`y=b+dt`$。在长度至多 $`2n/d`$ 的区间上沿用 [107 式 (2)](107-marked-paths.md) 的筛证明，取筛用素数 $`H^{10}<\ell\le n^{1/48}`$，去掉整除 $`v`$ 的素数。$`d`$ 可逆，两形式各给一个不同的禁类，因为若有命中则 $`\ell\mid d_y`$。删去素数的倒数和为 $`O(H^{-9})`$，此处只计区间内整除 $`v`$ 的素数。保留平方自由分母至 $`n^{1/6}`$，对数期望至多 $`2(H/48+O(1))`$，故筛权总量 $`\gg (H/h)^2`$。平移弧可直接用半宽 $`d/(16n)`$，因间距至少 $`n^{-1/3}`$，且在原点小弧上移去起点相位后实部至少为计数的一半。这样得到每类 $`O((n/d)h^2/H^2)`$。

由约数函数支配 $`2^{\omega(d)}`$，双重调和和及二进分段给出

```math
 \sum_{d\le X}M_d\ll nh^4/H^2,\qquad
 \sum_{d>B}2^{\omega(d)}/d^2\ll (1+\log B)/B .
```

当 $`d_y>1`$ 时必有 $`d_y>B`$。按 (2) 及大分母的平凡界，

```math
 \sum_{y\in J_v,\ d_y>1}\frac h{d_y}
 \ll\frac{nh^3(1+\log B)}{H^2 B}+\frac{nh}{X}
 =o(n/H^2). \qquad (3)
```

这给出 (1) 首式。对 $`S_\sigma=\sum_{y\in J_v,\ d_y>1}\sigma z_y`$，还给出 $`|\mathbb E_\sigma S_\sigma|=o(n/H^2)`$。事实上阶为 $`d`$ 的根在全嵌入平均后为 $`\mu(d)/\varphi(d)`$，按中国剩余定理在每个素数处平均非平凡根即可，且 $`d/\varphi(d)\ll h`$。

## 2. 同一嵌入中的两行

固定 $`y`$，令 $`d=d_y>X`$。对任意另一位置 $`w`$，商 $`z_y/z_w`$ 的阶 $`D`$ 为平方自由数，至多 $`n^4`$。每个只整除 $`d`$ 而不整除 $`d_w`$ 的素数都保留，故 $`d/\gcd(d,d_w)\mid D`$。不必假定两行独立。因此

```math
 \begin{aligned}
 \sum_{w\in J_v}\left|\mathbb E_\sigma\sigma(z_y/z_w)\right|
 &\ll \frac h d\sum_{l\mid d}l\,2^{\omega(l)}(n/l+1)\\
 &\le h(n/d+1)3^{\omega(d)}
 \ll h(n/\sqrt d+\sqrt d).
 \end{aligned}
```

第一行把公因数换成其所有正因子之和，并数 $`l\mid w(v-w)`$ 的剩余类。末行用 $`3^{\omega(d)}\ll\sqrt d`$。当 $`d`$ 接近 $`n^2`$ 时末项尚嫌大，改在这些项用 $`3^{\omega(d)}\ll d^{1/4}\le\sqrt n`$，常数只须吸收小于 81 的素数。于是统一上界为 $`O(h(n/\sqrt X+\sqrt n))`$。小分母对由 (2) 直接数，得

```math
 \mathbb E_\sigma |S_\sigma|^2
 \ll (nh^4/H^2)^2+nh(n/\sqrt X+\sqrt n)=o(n^2/H^2). \qquad (4)
```

## 3. 取对数

每个嵌入都满足

```math
 \frac{\|\sigma Y_v\|_{\rm F}^2}{4n}
 =1+u_\sigma,\qquad u_\sigma=\frac{R_v+\Re S_\sigma}{2n}\ge-1/2.
```

由 (2) 取 $`d=1`$ 和 (4)，$`\mathbb E u_\sigma^2=o(H^{-2})`$。用 $`u-2u^2\le\log(1+u)\le u`$ 及 (3)，即得 (1) 末式。按 [465 式 (3)](465-height-potoo.md)，充分条件现在为

```math
 4\Delta h_\infty(Y)\ge H^{-2}(\Delta M_{\rm arc}/n-1/2304). \qquad (5)
```

这是对每个充分大偶数的要求。估计 (3)、(4) 仅控制非平凡相位，没给 $`d=1`$ 层的方向。下一步保留不同和数之间的交叉项，检验预筛能否由一组共同的单位根系数代替。

Lean 核验局部标记、等差数列计数中的代价、平方范数、对数夹逼及两个背景等式。筛、分母求和、二阶估计、张量值和归约为纸面证明。
