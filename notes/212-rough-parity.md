# 212 · 双空行上，合数平方和落在哪一半

2026-12-16 · [题面](../README.md) · [短除数权](211-rough-gauge.md) · [Lean](../lean/RoughParity.lean)

用 [211](211-rough-gauge.md) 的 $`A,D,\theta,\rho,M`$，仍取双空行。以下 $`\lambda(x)=(-1)^{\Omega(x)}`$ 是完全乘性的刘维尔函数，素因子按重数计算。置

```math
 \langle f\rangle_w=\frac{\mu_0(f)}{M\mathfrak S(w)},\qquad
 E=A\mathbf1_{\lambda=1},\quad O=A\mathbf1_{\lambda=-1}-P,
```

其中 $`P`$ 为素数指示。区间内 $`E,O`$ 都只支撑在合数上，$`A-P=E+O`$。对每个中心和移位，任选一端都有

```math
 \boxed{\langle E^2\rangle_w=1+2\rho+O(\rho^2),\qquad
 \langle O^2\rangle_w=2\rho+O(\rho^2).}\qquad (1)
```

这里保留了另一端也为粗数这一条件。证明需要比单端无条件的奇偶消去多处理一个筛。

## 1. 长余因子的符号

对任意固定 $`C>0`$ 和 $`n^\rho\le T\le n`$ 有

```math
 \sum_{a\le T,\ a\ {\rm rough}}\lambda(a)
 \ll_C (T/H)h^{-C}.\qquad (2)
```

给出细节以核对这种随参数变化的精度。对 $`0\le s\le v`$，先按倒数求和。用无重复素数的有序展开，再去掉互异限制，得到对任意固定 $`N`$ 一致的公式

```math
 \sum_{a\le Z^s,\ a\ {\rm rough}}\frac{\lambda(a)}a
 = R(s)+O_N(H^{-N}),\qquad
 R(s)=1+\sum_{j\ge1}\frac{(-1)^j}{j!}
 \int_{\substack{t_i\ge1\\ \sum t_i\le s}}\prod_i\frac{dt_i}{t_i}.
```

非平方自由项绝对值和至多 $`O(H/Z)`$。有序展开引入的重复项至多 $`O(e^B\sum_{p>Z}p^{-2})`$，$`B=\sum_{Z< p\le n}1/p=\log v+o(1)`$。换成积分时逐变量固定其他坐标，每次只是区间。由带经典误差的素数定理和分部求和，单次替换误差为任意对数负幂，累加损失至多 $`\exp(\max(B,\log v))`$。

在总和为 $`s`$ 的截面乘 $`s=\sum t_i`$，对称后消去一个分母，得 $`sR'(s)=-R(s-1)`$，$`s>1`$，初值在 $`[0,1]`$ 上为 1。积分得 $`sR(s)=\int_{s-1}^s R(t)dt`$，故由首个零点反证可知它始终为正，且递减，$`R(s)\le1/\lfloor s\rfloor!`$。对倒数和分部求和，连续项为初值与 $`\int_1^{\log_Z T} Z^s R'(s)ds`$ 之和。至 $`\rho v/2`$ 的部分至多 $`O(n^{\rho/2})`$，以后用阶乘界和 $`\int_0^{\log_Z T} Z^s ds\le T/\log Z`$。因 $`\rho v\asymp k^{3/2}`$，得到 (2)。

## 2. 加上对端筛

把 $`A(x)^2`$ 展开为两个短除数条件，记其最小公倍数为 $`b\le D^2`$。写 $`x=ba,\ T=n/b\ge n^{2\rho}`$。只需在 $`a\in I/b`$ 上计粗数，并避开 $`ba\equiv w\bmod p`$，其中 $`p\le Z,\ p\nmid w`$。其余小素数的禁类已自动避开。因为 $`b`$ 粗，每个筛模对应一个既约类。

可在长度参数 $`T`$ 上原样使用 [210 式 (1)](210-rough-prefix.md) 的证明，筛限仍用原 $`Z`$。确实 $`\log Z\ge(\log T)^{1/2}`$，层数不超过 $`v`$，且 $`\log T\ge 2\rho H`$，损失任意固定对数幂均可补足。取 $`F(i)=(-1)^{i+1}`$，这与所需符号只在非平方自由项上可能不同。每个既约类模 $`q`$ 中这些项至多 $`O(T/(qZ)+\sqrt T)`$，按平方因子求和即可。这里仅用 $`q\le n^{\rho/4}\le T^{1/8}`$，故累计误差仍合格。

用 211 第 2 节的阶数，筛余项由不带符号的粗数控制。主项由 (2) 和禁类密度 $`V_Z\mathfrak S(w)(1+O(H/Z))`$ 给出，两个端点均超过 $`n^\rho`$。于是每个 $`b`$ 的带符号和绝对值至多

```math
 O_C\left(\frac{n}{bH}V_Z\mathfrak S(w)h^{-C}\right).
```

每个除数系数有界，按 $`\sum_{d,e\in\mathcal D}1/[d,e]\ll v^3`$ 加总，且 $`\lambda(ba)=\lambda(b)\lambda(a)`$。由此

```math
 \langle\lambda A^2\rangle_w=O_C(h^{-C}).\qquad (3)
```

## 3. 去掉素数后的不对称

去掉符号时对端仍照上述办法筛，或同时筛两端后用同端正交计算。故

```math
 \langle A^2\rangle_w=M\left(\alpha^2+\frac{(1-\alpha)^2}{G-1}\right)
 +O_C(h^{-C}),\qquad
 \langle P\rangle_w=1+O_C(h^{-C}).
```

第二式用 [205](205-mid-marks.md) 或 210。为多保留一项，在 211 估计 $`G`$ 时把分界从 $`n^\rho`$ 降至 $`n^{1/k}`$，分组阶数中同样以 $`1/k`$ 代替 $`\rho`$。此时首组阶数仍与 $`k`$ 同阶，阶乘尾仍小于任意 $`h^{-C}`$。因而 $`G/M=\theta+O(1/k)`$，总平方和为 $`1/\theta+O(1/k)`$。由 (3) 两个奇偶部分各得一半。奇数侧扣去 $`P`$ 时因 $`PA=P`$ 恰减一份素数质量，得到 (1)。

对 [211 式 (2)](211-rough-gauge.md) 中的双合数和，若直接删去含 $`O`$ 的两项，用

```math
 (A-P)(x)(A-P)(y)-E(x)E(y)
 = O(x)(A-P)(y)+E(x)O(y)
```

和 Cauchy，则所得误差上界为 $`O(M\mathfrak S(w)\sqrt\rho)`$。其中 $`M\sqrt\rho\asymp k^{7/4}`$，即使奇异级数有界也没有得到绝对小量。这里只指出这一估计不够，实际带符号误差未定。下一步应保留两端同时出现的符号，再查哪几个混合项可以单独求出。

[RoughParity.lean](../lean/RoughParity.lean) 在 [009](009-marks.md) 的严格环境通过 7 条有限声明，仅用标准三公理。核验平方和拆分、归一化、展开余项、扣除素数和误差尺度的代数。积分逼近、筛法和渐近结论为纸面推导。原命题未证。
