# 211 · 把整张赋值表的偏差移到两端合数上

2026-12-16 · [题面](../README.md) · [单端分布](210-rough-prefix.md) · [Lean](../lean/RoughGauge.lean)

[016](016-paired.md) 用偶数个素因子的合数替换素数，[025](025-two-marks.md) 从两端各提一个长素数。这里要求保留 [209](209-edge-rate.md) 的两端粗性，并对**整张赋值表**同时适用。下面构造同一个短除数权，使每个正尺度测试都能去掉两条素数轴。只剩合数的和仍有符号。

## 1. 短除数空间

用 [210](210-rough-prefix.md) 的双空行、$`I,I',\mu_0,V_Z,p_I`$。置

```math
 \rho=k^{-1/2},\quad \theta=1/2-\rho,\quad D=n^\theta,\qquad
 M=HV_Z,\quad \alpha=1/M .
```

令 $`\mathcal D`$ 为不超过 $`D`$ 的平方自由粗数，含 1。用 $`\mu(d)`$ 表示 Möbius 函数。定义

```math
 b_d(x)=\prod_{p\mid d}(p\mathbf1_{p\mid x}-1),\qquad
 G=\sum_{d\in\mathcal D}\frac1{\varphi(d)},\qquad
 A(x)=\alpha+\frac{1-\alpha}{G-1}
      \sum_{1< d\in\mathcal D}\frac{\mu(d)b_d(x)}{\varphi(d)} .
```

没有短素因子时 $`b_d=\mu(d)`$，所以 $`A=1`$。尤其每个区间内的素数都满足这个等式。对 $`|F|\le1`$，令

```math
 U_{I,F}(x)=F(\omega(x)-1)-p_I(F)
       -\frac{F(0)-p_I(F)}{1-\alpha}(A(x)-\alpha).
```

在素数上 $`U_{I,F}=0`$。对任意两个这样的函数及固定 $`C>0`$ 有

```math
 \boxed{\mu_0(U_{I,F}(x)U_{I',T}(y))
 =\mu_0(F(i)T(j))-\mathfrak S(w)H^2m_I(F)m_{I'}(T)+O_C(h^{-C}).}
 \qquad (1)
```

这里 $`y=w-x,\ i=\omega(x)-1,\ j=\omega(y)-1`$。线性组合时，误差最多乘以两端系数绝对值和的乘积。特别是单个二元表格可用两个指示函数，所有表格的误差求和只损失 $`O(v^2)`$。

## 2. 核对筛模和误差

先看 $`G`$。按素数乘积放宽得 $`G\ll v`$。把 $`1/\varphi(d)`$ 换成 $`1/d`$ 并补上粗数中非平方自由项，误差 $`O((v^2+H)/Z)`$，因为 $`d`$ 至多有 $`v`$ 个素因子，平方倍数的调和和可直接求和。在 $`d\le n^\rho`$ 部分用 Mertens 乘积得 $`O(1+\rho v)`$。更大部分用分组筛和分部求和得

```math
 G=(1+o(1))\theta M,\qquad M\sim e^{-\gamma}v.
```

具体地，对上端 $`s\ge n^\rho`$，把 [202 第 2 节](202-sieve-end.md) 的筛限换成 $`Z`$，各组取偶阶 $`2\lfloor\rho v/32\rfloor+2i`$。总模数至多 $`n^{\rho/4}`$，取整误差至多 $`n^{\rho/3}`$。每组尾为阶乘级，$`\rho v\asymp k^{3/2}`$，故总相对误差为 $`O_C(h^{-C})`$。这一估计在下文也用到，精确主项始终保留 $`G`$。

把 $`A`$ 展成 $`\sum_{e\in\mathcal D}a_e\mathbf1_{e\mid x}`$。常数项 $`a_1=1`$，其余系数满足

```math
 |a_e|\le\frac{1-\alpha}{G-1}\frac e{\varphi(e)}
               \sum_{d\in\mathcal D}\frac1{\varphi(d)}\ll 1,
 \qquad \sum_{e\in\mathcal D}\frac{a_e}{e}=\alpha .
```

末式由每个非空乘积的独立均值为零得到。以下所有计算都可先把 $`A`$ 换成 $`A-\alpha`$，此时末式右端为零。

- 一端取 $`F`$，另一端取短除数 $`e`$。照 210 第 3 节筛另一端至 $`Z`$，使用本节偶阶。总模数至多 $`Dn^{\rho/4}`$，小于 (210.1) 的上限。小筛模和粗除数分解唯一，组数只损失 $`O(h)`$。若 $`(e,w)=1`$，主项为 $`H^2m_I(F)V_Z\mathfrak S(w)/\varphi(e)`$。换成分母 $`e`$ 只花相对 $`O(v/Z)`$。若 $`(e,w)>1`$，用整除 $`e`$ 的整数个数上界，因 $`\sum_{(e,w)>1,e\in\mathcal D}1/e\ll Hv/Z`$，即使乘 $`H^2`$ 也可略去。筛尾用 $`F=1`$ 与绝对系数，调和损失 $`O(v)`$。
- 两端各取一个短除数 $`d,e`$。互素时 CRT 主项为 $`M^2\mathfrak S(w)/(de)`$。所有取整余项至多 $`O(H^2D^2 n^{\rho/3}/n)`$。公共素因子必须整除 $`w`$，真实和可按含此因子的行计数，每行至多 $`4^v`$ 项，总代价 $`O(H^3 4^v/Z)`$。独立主项中共享因子按 $`\sum_{p>Z}1/p^2`$ 计，损失也可略去。
- 同一端的两个短除数用最小公倍数。取整预算相同，主项的绝对系数和按 $`\sum_{d,e\in\mathcal D}1/[d,e]\le\prod_{Z< p\le D}(1+3/p)\ll v^3`$ 控制。

因此 $`A-\alpha`$ 与对端任一赋值函数、对端的 $`A-\alpha`$ 的配对都为 $`O_C(h^{-C})`$。展开后用 210 式 (3) 得 (1)。这里不要求 $`A`$ 非负。

## 3. 代价与余下的带符号和

在独立整除模型中每个 $`p>Z`$ 以概率 $`1/p`$ 命中。$`b_d`$ 两两正交，平方均值是 $`\varphi(d)`$。把均值固定为 $`\alpha`$，在无命中点要求值为 1。若非恒定项系数为 $`c_d`$，则

```math
 (1-\alpha)^2=\left(\sum_{d>1}c_d\mu(d)\right)^2
 \le (G-1)\sum_{d>1}\varphi(d)c_d^2.
```

等号恰为第 1 节给出的系数。由第 2 节同端计算，对真实粗数、所有一致有界的整除系数，上述均方与实测均方的差乘 $`M`$ 后仍为 $`O_C(h^{-C})`$。令 $`P`$ 为素数指示。因 $`PA=P`$，在区间 $`I`$ 上得到最小代价

```math
 \frac Hn\sum_{x\in I,\ x\ {\rm rough}}(P(x)-A(x))^2
 = M\left(\alpha^2+\frac{(1-\alpha)^2}{G-1}\right)-1
   +O_C(h^{-C})=1+o(1).
```

最小性只在所述短除数空间和模型约束下成立。区间端点的相对误差 $`O(H^{-5})`$ 已吸收。

取 $`F=T=\mathbf1_{\{0\}}`$ 时，素数幂可删，因 $`|A|\ll2^v`$，含高次幂的行数至多 $`O(H\sqrt n)`$。由素数定理 $`p_I(F)=\alpha+O_C(h^{-C})`$，在配对中替换此常数只需第 2 节的混合估计。等价地直接展开 $`(P-A)(P-A)`$。于是，记

```math
 B(w)=\frac{H^2}n
 \sum_{\substack{x\in I,\ y=w-x\\ x,y\ {\rm rough\ composite}}} A(x)A(y),
 \qquad
 \frac{J(n)}n=\Delta(n)+B(n)-A_n B(w)+o(1).\qquad (2)
```

第二式用 [202 式 (4)](202-sieve-end.md) 和 $`B(w)=\delta_w+o(1)`$，$`A_n`$ 仍是题面移位平均。还须证明右边在每个充分大的偶数上至少为 $`-1/1152`$ 加固定正余量。单端平方代价并不能控制该差。下一步检验双合数上哪些赋值层实际承担这个代价。

[RoughGauge.lean](../lean/RoughGauge.lean) 在 [009](009-marks.md) 的严格环境通过 8 条有限声明，限标准三公理。核验局部矩、配方最小性、素数消去、相关展开与能量代数。筛估计、渐近式和原题归约为纸面推导。原命题未证。
