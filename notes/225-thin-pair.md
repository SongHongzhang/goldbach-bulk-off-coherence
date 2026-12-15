# 225 · 两端同时去掉半素数

2026-12-16 · [题面](../README.md) · [Lean](../lean/ThinPair.lean)

沿用 [224](224-smooth-blocks.md) 和 [217](217-ternary-pair.md)，两端取 $`T=T_*=\sqrt n Z^{-\log v}`$，$`v=h^{60},\ h=\log H,\ H=\log n,\ Z=n^{1/v}`$。在 $`F_T`$ 中再删去恰有两个素因子的位置，得到 $`F'`$。对中心与每个移位 $`w`$ 一致有纸面估计

```math
 \boxed{(P*P)(w)=(F'*F')(w)+o(n).} \qquad (1)
```

所以构造 224 式 (3) 的矩阵前可以删去任一端 $`B=2`$ 的行，式 (4) 中的矩阵量随之更新，仍缺该下界。

## 1. 回换另一端

保留半素数 $`x=pq,\ p<q`$ 满足 $`x\ge n/H^{40}>T^2`$，故 $`q>T`$，$`M_T(x)=1-\mathbf1_{p\le T}`$。取 $`E(x)=H\mathbf1_{x=pq,\ T<p<q}`$，两因子均为素数，暂不施加端点和除数带限制。记 $`A=A_T`$。则

```math
 (F'*F')(w)=((P-A+E)*(P-A+E))(w)+o(n).
```

新增项抵消保留半素数上的负号。它支撑在粗数上且至多为 $`H`$，故 224 第 3 节删坏行与替换对数的估计仍适用。由该篇式 (2)，只需证 $`E*A,E*P,E*E`$ 各为 $`o(n)`$。

记 $`\mathcal B=(T,\sqrt{2n}]`$。由 [221](221-farey-cut.md) 所用的素数倒数估计，$`\sigma=\sum_{p\in\mathcal B}1/p\ll(\log v)/v`$。下标 $`p`$ 仅取素数。固定较小者再数另一素数得 $`\sum_{x\le 2n}E(x)\ll n\sigma`$。

## 2. 短和端的主项消失

令 $`s=w-1`$。对任意固定 $`C>0`$ 和充分大的 $`B_0`$，

```math
 \sum_{\substack{k\le\sqrt n/H^{B_0}\\P^+(k)\le T}}
 \max_{(b,k)=1}\left|\sum_{\substack{x\le s\\x\equiv b\bmod k}}E(x)
 -\frac1{\varphi(k)}\sum_{x\le s}E(x)\right|\ll_C nH^{-C}.
```

按 [210 第 2 节](210-rough-prefix.md) 对两个素数列用乘法大筛。两因子大于模数的全部素因子，主特征项精确。导子 $`c\le H^M`$ 的非主特征固定 $`q\le s/T`$，在 $`T<p<q,\ p\le s/q`$ 用 Siegel–Walfisz，任意对数节省可吸收 $`H`$、$`q`$ 的调和和及短导子求和。长导子按 $`p,q`$ 的二进段 $`U,V`$ 分盒，固定 $`q`$ 后仍为一个区间。在 $`k=cl,\ R<c\le 2R`$ 下展开区间的有限 Fourier 系数，同 210 得

```math
 \ll\frac{H^2}{\varphi(l)}
 \left(\frac nR+\frac n{\sqrt U}+\frac n{\sqrt V}+R\sqrt n\right).
```

两段参数均至少 $`T/2`$，取大 $`M,B_0`$ 即可。

照 224 第 2 节对 $`y=w-x`$ 分组筛。展开后 $`k=ld`$，$`d\le T`$ 粗，$`l`$ 只含不大于 $`Z`$ 的素因子，且 $`k\le\sqrt n Z^{-(\log v)/2}`$。非单位类没有贡献。小素数避开密度仍为 $`V'_w\ll hv/H`$，分解唯一，误差展开的重数至多 $`O(h)`$。用上式及分组相对误差 $`O_B(v^{-B})`$，取绝对值时粗 $`d`$ 的 $`1/\varphi(d)`$ 之和为 $`O(v)`$，总筛误差为 $`O_B(nh\sigma v^{2-B})+o(n)`$。故由 224 的粗 Möbius 调和消去，

```math
 (E*A)(w)=H V'_w\left(\sum_{x\le s}E(x)\right)
 \sum_{\substack{d\le T,\ d\ {\rm rough}\\(d,w)=1}}\frac{\mu(d)}{\varphi(d)}
 +o(n)=o(n).
```

## 3. 联合上筛

每个半素数端指定一枚 $`p\in\mathcal B`$ 并要求 $`p\mid x`$。其余仅保留两端无 $`\le z=n^{10^{-7}}`$ 素因子的条件，素数端不超过 $`z`$ 的损失至多 $`O(H^2z)`$。取 [017 第 4 节](017-absolute.md) 的联合上筛平方，筛指标上限 $`R_0=n^{2\cdot10^{-6}}`$。每个展开项的两列模数由各自指定的素数（没有则取 1）乘以固定小素数积得到，可直接用 [016 式 (4)](016-paired.md)。确实

```math
 \sqrt{2n}R_0^2 < w^{0.5001},\qquad
 H^2 R_0^2 n^{1-1/10000+o(1)}=o(n).
```

后式已支付两重筛指标及全部展开系数。指定素数都超过 $`z`$，筛主项乘子与它们无关，至多为 $`O(h/H^2)`$。两端指定素数不同时密度为倒数之积。相同时必须整除 $`w`$，密度才是其倒数。因此

```math
 (E*P)(w)\ll nh\sigma+o(n),\qquad (E*E)(w)\ll nh\left(\sigma^2+\sum_{p\in\mathcal B,\ p\mid w}1/p\right)+o(n).
```

附加项为 $`O(1/T)`$，两式均为 $`o(n)`$。合并即得 (1)。下一步考察更多素因子下的窄带节省能否抵消组合数。

[ThinPair.lean](../lean/ThinPair.lean) 按 [009](009-marks.md) 严格通过 8 条有限声明，仅用标准三公理的子集，覆盖半素数判定、同素数修正的求和、删层展开和标记。分布定理、筛估计、渐近转移与原题未作 Lean 证明。
