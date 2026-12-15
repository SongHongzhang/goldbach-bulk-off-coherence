# 210 · 分开两端的赋值，一端能算到哪里

2026-12-16 · [题面](../README.md) · [中段标记](205-mid-marks.md) · [外推](209-edge-rate.md) · [Lean](../lean/RoughPrefix.lean)

在 [202](202-sieve-end.md) 的对角阵中分别记录两端的赋值。两个尺度的比为有理数时，可将两端对角元分别取整数幂，再相乘并调整共同尺度。连续延拓后能用两个独立变量。

## 1. 每个模数可以选择自己的函数

沿用 [209](209-edge-rate.md) 的 $`H,h,k,v,Z=n^{1/v}`$，$`v\asymp k^2`$。没有素因子 $`p\le Z`$ 的正整数称为粗数。记

```math
 a_F(x)=\mathbf1_{x>1,\ x\ {\rm rough}} F(\omega(x)-1),
 \qquad S_F(s)=\sum_{x\le s}a_F(x),
```

支撑外直接取零。对任意固定 $`A,j>0`$ 存在 $`B`$ 使得

```math
 \sum_{d\le\sqrt n/H^B}\tau(d)^j
 \sup_{|F|\le1}\max_{\substack{s\le n\\(b,d)=1}}
 \left|\sum_{\substack{x\le s\\x\equiv b\bmod d}}a_F(x)
          -\frac{S_F(s)}{\varphi(d)}\right|
 \ll_{A,j} n H^{-A}.\qquad (1)
```

先固定端点和实函数，不加除数权。素数项由 [Bombieri–Vinogradov 定理第 9.2 节](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12) 处理。每个粗合数唯一写成 $`x=pr`$，其中 $`p`$ 为最小素因子，$`r>1`$ 粗。置 $`m=P^-(r)`$。在 $`p>Z,\ pr\le s`$ 下用三个前缀

```math
 F(\omega(r))\mathbf1_{p< m}
 + F(\omega(r)-1)(\mathbf1_{p\le m}-\mathbf1_{p< m}).
```

这对平方和更高幂同样精确。

## 2. 在乘法大筛之前分离边界

每个模数的非单位主项至多为 $`O(nH/(Z\varphi(d)))`$，因为只能由大于 $`Z`$ 的素因子贡献。用特征正交，写 $`d=cl`$，其中 $`c>1`$ 为导子。来自 $`l`$ 的互素条件分别放在两个变量上。对 $`c\le H^M`$ 逐个固定 $`r\le n/Z`$。各前缀只要求在 $`[Z,s/r]`$ 内一个区间求素数特征和。由 Siegel–Walfisz，任意固定 $`N`$ 下绝对值至多为 $`O_{M,N}((s/r)H^{-N}+H)`$，第二项支付去掉整除 $`l`$ 的素数。这里 $`\log Z=H/v\ge H^{1/2}`$。对 $`r`$、短导子和 $`l`$ 求和，用 $`1/\varphi(cl)\le1/(\varphi(c)\varphi(l))`$，取充分大的 $`N`$ 即可。

长导子情形按 $`p\in[U,2U),r\in[V,2V)`$ 分成二进盒。非空盒有 $`UV\le n,\ U,V>Z/2`$。对每个 $`r`$ 在长度 $`U`$ 的循环群上展开前缀指示。由有限几何级数，第 $`i`$ 个系数绝对值至多 $`C/(1+\min(i,U-i))`$，这些上界之和为 $`O(H)`$。逐频率提出此界，余下两列系数绝对值至多 1，与导子和本原特征无关。对固定 $`l`$、$`R< c\le2R`$，由[乘法大筛第 14.1 节](https://people.math.harvard.edu/~landesman/assets/analytic-number-theory-notes.pdf#page=89) 和 Cauchy，与 [174 第 3 节](174-rough-pair.md) 同样得到

```math
 \ll\frac H{R\varphi(l)}
 \sqrt{(U+R^2)(V+R^2)UV}
 \ll\frac H{\varphi(l)}
 \left(\frac nR+\frac n{\sqrt U}+\frac n{\sqrt V}+R\sqrt n\right).
```

因 $`R\ge H^M/2`$ 且 $`R\le\sqrt n/H^B`$，选大 $`M,B`$ 可吸收盒数、导子段数和 $`\sum_l1/\varphi(l)`$。

最后按 $`\omega-1`$ 的单层指示分别使用上述估计。只有 $`O(v)`$ 层，故可把函数上确界放进模数和。端点先取间距 $`n/H^K`$ 的网格，相邻间隔的平凡误差为 $`O(n/(H^K\varphi(d))+1)`$，先定 $`K`$ 再提高网格上各点的精度。加除数幂用 Cauchy，另一因子用单模误差 $`O(n/\varphi(d))`$ 与固定除数矩。得 (1)。

## 3. 中段记录与两端中心化

沿用 [205](205-mid-marks.md) 的 $`\mu,D_y,Y,u,V_Z`$。令 $`I`$ 是第一端的区间，$`I'=w-I`$，置

```math
 m_I(F)=\frac1n\sum_{x\in I}a_F(x),\qquad p_I(F)=m_I(F)/m_I(1).
```

用 $`\mathbb E_*`$ 表示右端中段各素数独立、$`p\nmid w`$ 时以 $`1/(p-1)`$ 命中、$`p\mid w`$ 时从不命中。对任意 $`|f|,|F|\le1`$ 及固定 $`C>0`$ 有

```math
 \mu(a_F(x)f(D_y))
 =H^2 m_I(F)V_Y\mathfrak S(w)\mathbb E_* f+O_C(u^{-C}).\qquad (2)
```

确实，205 第 3 节的筛模与指定中段命中积之积小于 $`n^{1/3}`$，用 (1) 取代素数分布。与 $`w`$ 不互素的模数会使左端含有不超过 $`Z`$ 的素因子，贡献严格为零。截断余项和分组筛误差用 $`F=1`$ 的非负上界。由 202 的分组筛在单端用筛限 $`Z`$，有 $`m_I(1)=V_Z(1+O_C(u^{-C}))`$，因为截断阶数可取正比于 $`v`$，阶乘尾小于任意 $`u^{-C}`$。加总代价只损失 $`u`$ 的固定次幂。

用 $`\mu_0`$ 表示限制到双空行的 $`\mu`$。取右端记录为空，再交换一次两端，设 $`i=\omega(x)-1,\ j=\omega(w-x)-1,\ p=p_I(F),\ q=p_{I'}(G)`$。对 $`|G|\le1`$ 得

```math
 \boxed{\mu_0(F(i)G(j))
 = H^2\mathfrak S(w)m_I(F)m_{I'}(G)
   +\mu_0((F(i)-p)(G(j)-q))+O_C(u^{-C}).}\qquad (3)
```

因为 $`\mu_0(1)=H^2 V_Z^2\mathfrak S(w)+O_C(u^{-C})`$，而单端中心化项均为 $`O_C(u^{-C})`$。

取 $`F(i)=z^i,G(j)=t^j`$，$`z,t\in[0,1]`$，含 $`0^0=1`$。在 [209](209-edge-rate.md) 的有界权重外推中用 $`z=t`$，第一项外推后给出 $`\mathfrak S(w)+o(1)`$。独立基准的高层尾同样为 $`o(1)`$，因为两端总共至少有 $`r+2`$ 个因子时，一端至少有 $`r/2`$ 个。取该端最小的 $`\lfloor\theta r\rfloor`$ 个，其积不超过 $`n^{2\theta}`$，照 209 第 2 节在单端筛后与另一端总质量相乘即可。零层用素数定理和 $`H^2/Z=o(1)`$ 排除高次幂。外推后仍要控制第二项在中心减去移位平均的下界。下一步尝试用短除数消去两端的素数行。

[RoughPrefix.lean](../lean/RoughPrefix.lean) 在 [009](009-marks.md) 的环境严格通过 6 条声明，仅标准三公理。核验前缀等号情形、大筛乘积的代数上界、分层与中心化误差。分布、筛法与渐近结论为纸面推导。原命题未证。
