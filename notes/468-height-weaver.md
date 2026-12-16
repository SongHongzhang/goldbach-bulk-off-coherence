# 468 · 无须预筛的连续幂与相同的局部因子

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightWeaver.lean)

[467](467-height-kea.md) 在取两项几何和前删去了含小素因子的位置。下面保留 [465](465-height-potoo.md) 的整个 $`I_v`$，只用同一张 Pascal 相位表的连续幂。矩阵有 $`n`$ 个非零因子，与和数 $`v`$ 无关。记 $`m=|I_v|\le n/2`$。

## 1. 补成相同形状

取正整数 $`K`$，每个位置用一行，行与行的列集不交。$`y\in I_v`$ 的行向量是

```math
 (1+z_y,1+z_y^2,\ldots,1+z_y^K,0,\ldots,0)
```

末尾补 $`K`$ 个零。另外 $`n-m`$ 行各用 $`2K`$ 个一。以 $`Y_v`$ 记这张 $`n\times 2Kn`$ 的整矩阵。若 $`d_y>1`$，该行第一项是整单位，即使后面存在等于二的项也无影响。若 $`d_y=1`$，非零项全部为二。按 [465 式 (1)](465-height-potoo.md)，任一二进处距离一、尺度一的读数为

```math
 \exp P_{1,2}(Y_v)=n-R_v/2 . \qquad (1)
```

所有奇有限处的指数均为零。令

```math
 S_\sigma=\sum_{y\in I_v,\ d_y>1}\frac1K\sum_{a=1}^K\sigma(z_y^a).
```

按行相加，得到

```math
 \|\sigma Y_v\|_{\rm F}^2=2K(n+R_v+\Re S_\sigma). \qquad (2)
```

取 $`K=Q`$ 时每个非平凡相位都给零。也可逐素数理解这个消去。均匀选择幂次，模 $`p`$ 以 $`1/p`$ 的概率为零，其余情况在非零类中均匀。非平凡标记的平均为 $`1/p-(1-1/p)/(p-1)=0`$，即使两个位置都被 $`p`$ 整除，标记二仍非零。代价是极长的行。

## 2. 只用双对数的幂

现在取 $`K=\lceil h^7\rceil`$。对阶为 $`d>1`$ 的相位，按各素数处的非平凡根平均，得到

```math
 \mathbb E_\sigma \sigma(z^a)
 =\prod_{p\mid d,\ p\ {\rm prime}}\frac{p[p\mid a]-1}{p-1}
 =\frac1{\varphi(d)}\sum_{l\mid d}\mu(d/l)l[l\mid a].
```

用 $`\sum_{l\mid d}\mu(d/l)=0`$，对连续幂求平均只剩取整误差。因此

```math
 \left|\mathbb E_\sigma\frac1K\sum_{a=1}^K\sigma(z^a)\right|
 \le\frac{\sum_{l\mid d}l}{K\varphi(d)}
 \le\frac1K\left(\frac d{\varphi(d)}\right)^2\ll h^2/K.
```

取 $`X=H^8`$。对 $`d\le X`$，[467 式 (2)](467-height-kea.md) 的证明只用了 $`d_y=d`$，未使用预筛，位置总数仍为 $`O(nh^4/H^2)`$。对 $`d>X`$，每个 $`z^a`$ 的阶至少为 $`d/K`$，故平均至多 $`O(Kh/X)`$，这里指平均的绝对值。得到

```math
 |\mathbb E S_\sigma|
 \ll nh^6/(KH^2)+nKh/X=o(n/H^2). \qquad (3)
```

## 3. 二阶误差

若 $`d=d_y>X`$，令 $`D`$ 为 $`z_y^a/z_w^b`$ 的阶。每个只整除 $`d`$ 而不整除 $`d_w`$ 的素数，除非整除 $`a`$，仍整除 $`D`$，所以 $`d\mid a\gcd(d,d_w)D`$。因此 [467 第 2 节](467-height-kea.md) 的求和界只多因子 $`K`$。当大分母出现在另一侧时交换两侧。两边皆小仍按个数估计。平均全部 $`a,b`$ 后，

```math
 \mathbb E |S_\sigma|^2
 \ll (nh^4/H^2)^2+Knh(n/\sqrt X+\sqrt n)=o(n^2/H^2).
```

因 $`m\le n/2`$，式 (2) 除以 $`2Kn`$ 后至少为一半。用 467 的对数夹逼及 $`R_v\ll nh^2/H^2`$，一致得到

```math
 \boxed{\frac{\exp(2h_\infty(Y_v))}{2K}
 =n+R_v+o(n/H^2)
 =3n-2\exp P_{1,2}(Y_v)+o(n/H^2).} \qquad (4)
```

特别地，取 $`K=Q`$ 时两个误差都严格为零。这里的局部读数和高度在同一张矩阵上反向变化。按 [465](465-height-potoo.md) 的记号，待证的充分条件是

```math
 \frac1{2K}\Delta\exp(2h_\infty(Y))
 \ge \frac{\Delta M_{\rm arc}-n/2304}{H^2}. \qquad (5)
```

左端先取各自的指数再作中心减移位平均。非平凡相位的误差已低于所需尺度。若要独立推出方向，须在把和按阶分开之前使用各和数的共同结构。下一步检查平均一个共同幂次时，卷积的实部与相位差平方的差别，特别是保留共轭符号是否会把主贡献换成另一种计数。

Lean 核验单素数混合、取整余数、乘积代价、阶下界、行平方和的求和、局部值与对数估计中的标量不等式。整体构造、有限处、二阶估计和充分性为纸面证明。
