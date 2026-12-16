# 390 · 同一扰动下不同公共根素数的对数下界

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightGale.lean)

沿用 [388](388-height-dawn.md) 和 [389](389-height-ash.md) 的取整与均匀扰动。对每个候选素模 $`q`$，存在一组扰动使

```math
 \log D_*\ge k\left(\log W-2\log m-4\log t-O(t^{-2})\right)
 =(198-o(1))k\log h . \qquad (1)
```

这里 $`t=\log h`$。下界在扰动平均上也成立。只用每个素数的首次整除。

## 1. 投影到一次因子

固定 $`d\mid m,\ d>2,\ r=\varphi(d)/2`$。设

```math
 A=W/(m^2 t^4),\qquad Y< p\le A^r,\qquad p\equiv\pm1\bmod d .
```

有 $`r`$ 个不同的根来自这一阶。每个根上，$`P`$ 取指定模 $`p`$ 值的概率是 $`(1+O(t^{-3}))/p`$，一致于根及取整的中心。

确实，389 第 2 节的投影计算改用模 $`p`$。差频率非零时，所构造的 $`Z`$ 在一个分量非零，在其余 $`r-1`$ 个分量均为零，故绝对范数至少为 $`p^{r-1}`$。反射及路径递推不变，所以最大坐标距离至少为 $`1/(4d p^{1/r})`$。用 389 第 3 节的乘积格，取 $`\delta=1/(12mA)`$。中央格只含零频率，故反演中非零频率的绝对值之和至多

```math
 \left(1+\frac{C\log(2/\delta)}{W\delta}\right)^k-1
 \ll t^{-3},
```

因为 $`\log(2/\delta)\ll t`$ 且 $`mt/(W\delta)=12/t^3`$。这给的是相对误差。特别地，允许上限超过 $`h^{190r}`$。

## 2. 把各个阶加到同一份样本上

只用 $`r\ge h^{1/3}`$，漏掉的总次数至多 $`h^{1/3}\tau(m)=h^{1/3+o(1)}`$。记 $`Z_r=\exp(\sqrt r)>Y`$。按 [Siegel–Walfisz 定理](https://kskedlaya.org/ant/chapter-11.html)，对 $`x\ge Z_r`$，两类分别有

```math
 \sum_{p\le x,\ p\equiv a\bmod d}\log p
 =x/\varphi(d)+O(x/\log^{30} x),\qquad a=1,-1.
```

这里 $`d\le m< h^2\le(\log x)^{12}`$，若从素数幂版本出发，高次项为 $`O(\sqrt x\log^2 x)`$。分部求和并乘以根数得

```math
 r\sum_{\substack{Z_r< p\le A^r\\p\equiv\pm1\bmod d}}\frac{\log p}p
 = r\log A-\sqrt r+O(r^{-10}).
```

系数为一来自 $`2r=\varphi(d)`$。以 $`S`$ 记所有保留的根每次命中加上 $`\log p`$ 的和，暂时允许重复。期望可逐项相加，无需各阶独立。因 $`\sum r=k`$（遍历全部阶），保留部分的 $`\sum\sqrt r\le kh^{-1/6}`$，故

```math
 \mathbb E S=k\log A+O(k/t^2).
```

## 3. 去重和剩余缺口

由 [387 式 (2)](387-height-forge.md)，每个样本上 $`0\le S\le\log N\le k\log(3T)`$。只有 389 第 1 节的多根异常上可能 $`S>\log D_*`$。其概率为 $`O(k^2/W+k^3/Y+k^3/W)`$。因此去重损失的期望为 $`o(k/t^2)`$，得 (1)。

[388](388-height-dawn.md) 的 $`B=m\prod_{p\le t}p`$ 满足 $`\log B=(2+o(1))t`$，故 $`k\log T=(208+o(1))kt`$。已保证约 $`198/208`$ 的门槛，仍差约 $`10kt`$。判向只允许远小于此的损失，例如 $`o(k/R)`$。高覆盖比例本身不够。下一步考察同一频率族的欧氏长度，检验乘积格产生的 $`2\log m`$ 损失能否去掉。

Lean 核验了扣除零频、尺度与分裂系数、求和、坏集扣除和取样本步骤。频率分离、素数分布和渐近合并为纸面证明。
