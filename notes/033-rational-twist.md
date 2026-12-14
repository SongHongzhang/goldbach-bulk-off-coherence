# 033 · 四变量和在有理点附近的主项

2026-12-14 · [题面](../README.md) · [前一篇](032-four-factors.md) · [Lean](../lean/RationalTwist.lean)

[032 式 (1)](032-four-factors.md) 要求双侧符号和有一定的指数衰减。本篇算出这个和在小分母弧上的贡献。两个余因子各有一个负的主项，相乘之后给出的衰减率比检验所需的多 1。以下是逐个和数的纸面估计。

## 1. 可以从检验中删去哪部分

令 $`m`$ 为充分大的偶数，$`H=\log m`$，$`h=\log H`$，$`\alpha=1/100`$，$`\alpha\le a,b\le1-\alpha`$。取 $`0\le s\le 2^{24}\log h`$，覆盖 032 中心与移位所用的全部节点。写 $`\delta=s/H`$，$`e(t)=\exp(2\pi i t)`$，$`\mathcal P_a`$ 为 $`(m^\alpha,m^a]`$ 中的素数集合。给出两种余因子权

```math
 B(u)=\lambda(u)\prod_{l\mid u,\ l\ {\rm prime}}(1-l^{-\delta}),
 \qquad W(u)=\sum_{dj=u}\mu(d)j^{-\delta}.
```

对 $`F=B`$ 或 $`W`$ 定义

```math
 T_a(t)=\frac Hm\sum_{p\in\mathcal P_a}
 \sum_{m^\alpha\le u\le m/p} F(u)e(pu t),\qquad
 Q_F(E)=m\int_E T_a(t)T_b(t)e(-mt)\,dt .
```

于是 $`Q_B(\mathbb R/\mathbb Z)`$ 正好为 032 的 $`Q_m(s;a,b)`$。固定任意 $`A>0`$，$`K=H^A`$。在圆上取所有既约分数 $`c/k`$，$`1\le k\le K`$，半径为 $`T_k/m`$，其中 $`0\le T_k\le K`$ 可任意指定，同分母用同一半径。记弧的并为 $`\mathcal M`$。令

```math
\begin{aligned}
 L_a(s)&=s\int_\alpha^a e^{-s(1-v)}\frac{dv}{v},&
 c_k(m)&=\sum_{c\bmod k,\ (c,k)=1}e(-mc/k),\\[3pt]
 J(T)&=\int_{-T}^T\left(\frac{\sin\pi t}{\pi t}\right)^2dt .
\end{aligned}
```

零点按连续性定义。两种权分别满足

```math
\boxed{
 Q_F(\mathcal M)=L_a(s)L_b(s)
 \sum_{k\le K}\frac{\mu(k)^2 c_k(m)}{\varphi(k)^2}J(T_k)
 +O_A(H^{-1/3}).}
\qquad (1)
```

因为 $`0\le L_a(s)\le\alpha^{-1}e^{-(1-a)s}`$，有

```math
 |Q_F(\mathcal M)|\ll_A h e^{-(2-a-b)s}+H^{-1/3}.
 \qquad (2)
```

特别地，即使取 $`T_k=K`$，乘回 032 的 $`e^{(1-a-b)s}`$，主项也只有 $`O(h e^{-s})`$。因此在 032 式 (1) 中允许只检验 $`Q_B(\mathcal M^c)`$，右边仍取 $`h^4`$。该文后面的插值只用到这个界的常数倍。弧随和数变化，三角不等式和移位系数的总绝对值上界 2 足够。这里的弧属于四变量和，未改变冻结题面的弧。

## 2. 一个完整周期留下哪些除数

先取 $`F=W`$。固定 $`D=m^{\alpha/4}`$，对 $`1\le k\le K`$ 写

```math
 C_k=\sum_{d\le D,\ k\mid d}\mu(d)d^{-1+\delta}.
```

若 $`(c,k)=1`$ 且 $`m^{\alpha/2}\le X\le m`$，则对任意固定 $`N>0`$

```math
 \sum_{u\le X} W(u)e(cu/k)
 =C_k\frac{X^{1-\delta}}{1-\delta}+O_{A,N}(XH^{-N}).
 \qquad (3)
```

对 $`d\le D`$，在 $`j\le X/d`$ 上先求相位 $`e(cdj/k)`$。模 $`k`$ 一个周期的均值为 $`\mathbf1_{k\mid d}`$，任意前缀去掉均值后的和至多 $`k`$。乘上单调权 $`j^{-\delta}`$，再以积分代替常数项的和，每个 $`d`$ 误差 $`O(k)`$，合计 $`O(kD)`$。

对 $`d>D`$，改为固定 $`j\le X/D`$。用 [Green 与 Tao 所列的 Davenport 估计 (1.3)](https://aif.centre-mersenne.org/item/10.5802/aif.2401.pdf#page=4)，对任意实相位 $`\theta`$ 一致有

```math
 \left|\sum_{d\le Y}\mu(d)e(\theta d)\right|
 \ll_M Y(\log Y)^{-M}\qquad(Y\ge 2).
```

这里 $`\theta=cj/k`$，两个端点都至少为 $`D`$，求和 $`X/j`$ 只损失一个对数。这个计算把所有非单位类包含在内。

## 3. 在收敛边界上求一次矩

一致地有

```math
 H C_k=-s\frac{\mu(k)}{\varphi(k)}
       +O_A(H^{-2/3}/k).
 \qquad (4)
```

不能把 $`C_k`$ 直接延长成实部小于 1 的无穷狄利克雷级数。取 $`Y=\exp(H^{1/10})`$，对 $`Y< d\le D`$ 用

```math
 \mathbf1_{k\mid d}=\frac1k\sum_{j\bmod k}e(jd/k)
```

和 Davenport 估计。分部求和只损失 $`O(H e^s)`$，故可得任意 $`H^{-N}`$。同理，在 $`\delta=0`$ 时零次矩与带 $`\log d`$ 的一次矩都可由 $`Y`$ 延长到无穷，尾项为任意对数精度。对实 $`z>0`$，

```math
 \sum_{k\mid d}\frac{\mu(d)}{d^{1+z}}
 =\frac{\mu(k)}{\zeta(1+z)}
   \prod_{l\mid k,\ l\ {\rm prime}}\frac1{l^{1+z}-1}.
```

若 $`k`$ 非平方自由，两端同为零。由 $`1/\zeta(1+z)=z+O(z^2)`$，零次矩为零，带 $`\log d`$ 的一次矩为 $`-\mu(k)/\varphi(k)`$。取右极限及求导的依据是刚才的尾界，也见 [016 第 3 节](016-paired.md)。对剩下的有限和展开 $`e^{\delta\log d}`$，余项至多

```math
 \ll\frac{\delta^2}k(1+\log Y)^3
 \ll H^{-17/10+o(1)}/k .
```

乘上 $`H`$ 得到 (4)。这也说明一个负号来自哪里。

## 4. 平方因子会改变分母

全圆上的换权误差不能直接应用于弧的子集。对 $`F=B`$ 单独写

```math
 B(u)=\sum_{r^2\mid u} b(r) W(u/r^2),\qquad
 b(r)=\prod_{l\mid r,\ l\ {\rm prime}}(1-l^{-2\delta}).
```

这是逐素数的生成函数恒等式，令 $`t=l^{-\delta}`$ 即有

```math
 \frac{1-x}{1-tx}\cdot\frac{1-t^2x^2}{1-x^2}
 =\frac{1+tx}{1+x}.
```

在 (3) 左边把 $`W`$ 换成 $`B`$，并要求 $`m^\alpha\le X\le m`$，则右边的系数要换为

```math
 C^B_k=\sum_{r\ge1}b(r)r^{-2+2\delta}C_{k/(k,r^2)} .
```

确实先截到 $`r\le H^{N+5}`$，将相位约分，$`X/r^2\ge m^{\alpha/2}`$，可用 (3)。原和剩余部分用 $`|W|\le1`$，系数尾用 (4) 和 $`\delta=o(1)`$，均在所需误差内。

对 $`r>1`$ 有 $`b(r)\le2\delta\log r`$。由 (4) 及 $`k/\varphi(k)=H^{o(1)}`$，要控制 $`H(C^B_k-C_k)`$，只需注意

```math
 \sum_{r\ge1}\frac{(k,r^2)\log r}{r^{2-2\delta}}
 \le\sum_{d\mid k}d\sum_{j\ge1}\frac{\log(jd_*)}{(jd_*)^{2-2\delta}}
 \ll \tau(k) k^{2\delta}(1+\log k).
```

其中 $`d_*=\prod_{l^e\parallel d}l^{\lceil e/2\rceil}`$，$`d\mid r^2`$ 等价于 $`d_*\mid r`$，且 $`d\le d_*^2`$。因为 $`k\le H^A`$，固定 $`A`$ 后有 $`\tau(k)=H^{o(1)}`$。故系数变化乘上 $`H`$ 后只有 $`H^{-1+o(1)}/k`$，(4) 对 $`C_k^B`$ 同样成立。

## 5. 先合并分子，再对弧宽积分

统一记两种系数为 $`C_k^F`$。定义支撑在 $`(0,1]`$ 的函数

```math
 V_a(y)=\sum_{p\in\mathcal P_a,\ p\le y m^{1-\alpha}}
 \frac1p\left(\frac{my}p\right)^{-\delta},
 \qquad \widehat V_a(t)=\int_0^1 V_a(y)e(ty)\,dy .
```

由 $`p>k`$ 和 (3) 在两端相减，对余因子分部求和，再换元 $`y=pu/m`$，得到对 $`|t|\le K`$ 一致的

```math
 T_a(c/k+t/m)=H C_k^F\widehat V_a(t)+O_{A,N}(H^{-N}).
 \qquad (5)
```

若下端为整数，单点误差至多 1。相位变差至多 $`2\pi K`$，外层只付出 $`H\sum_{p\in\mathcal P_a}1/p\ll H`$，均可提高 (3) 的精度吸收。主项已经与分子无关。弧两两不交，在乘积中应用 (5) 后先对分子求和。以 $`N>3A+5`$ 计算，总误差 $`O_A(H^{-1})`$，留下

```math
 \sum_{k\le K} c_k(m)(H C_k^F)^2
 \int_{-T_k}^{T_k}\widehat V_a(t)\widehat V_b(t)e(-t)\,dt .
 \qquad (6)
```

用素数倒数和的 Mertens 估计与分部求和，在 $`H^{-4}\le y\le1`$ 上有

```math
 sV_a(y)=L_a(s)+O(H^{-1+o(1)}).
```

具体地，去掉 $`y^{-\delta}`$ 损失 $`O(s\delta\log H)`$。上端从 $`a`$ 缩到 $`\min(a,1-\alpha+\log y/H)`$ 最多丢失 $`4\log H/H`$ 的对数长度。对 $`\alpha\le v\le1-\alpha`$，区间 $`(m^\alpha,m^v]`$ 上的素数倒数和为 $`\log(v/\alpha)+O_\alpha(1/H)`$，而 $`e^{-s(1-v)}`$ 的变差至多 1。更小的 $`y`$ 用 $`|V_a|\ll1`$。因此由 (4)

```math
 \left\| H C_k^F V_a+
   \frac{\mu(k)}{\varphi(k)}L_a(s)\mathbf1_{(0,1]}\right\|_2
 \ll_A H^{-2/3}/k .
```

对 (6) 用 Plancherel 和 Cauchy 不等式，替换两侧的总代价至多
$`H^{-2/3+o(1)}\sum_{k\le K}|c_k(m)|/k^2`$，由 $`|c_k(m)|\le k`$ 足够。两个区间指示的傅里叶变换相乘，中心相位正好被 $`e(-t)`$ 消去，故得 (1)。

最后 $`J(T)\le1`$，而对平方自由分母用中国剩余定理，

```math
 \sum_{k\ge1}\frac{\mu(k)^2|c_k(m)|}{\varphi(k)^2}
 =\prod_{l\mid m}\left(1+\frac1{l-1}\right)
 \prod_{l\nmid m}\left(1+\frac1{(l-1)^2}\right)\ll h .
```

这里乘积只跑素数，末步见 [003 第 2 节](003-energy.md)。这给出 (2)，无需断言截短的奇异级数接近完整乘积。

## 6. 核验范围

[RationalTwist.lean](../lean/RationalTwist.lean) 用 Lean 4.36.0 和同 [009](009-marks.md) 的 Mathlib 严格通过，仅标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/RationalTwist.lean
```

| 定理 | 核验内容 |
| --- | --- |
| BOC.RationalTwist.period | 本原单位根下一个完整周期的和 |
| BOC.RationalTwist.projection | 任意有限除数系数的整周期投影 |
| BOC.RationalTwist.localSeries | 平方因子修正的局部有理式恒等式 |
| BOC.RationalTwist.phaseSum | 有限相位和提取两个共同系数 |
| BOC.RationalTwist.decay | 两个衰减率与 032 检验的指数差 |

(1)–(6) 的解析估计尚未形式化。$`\mathcal M^c`$ 上仍缺逐偶数的双侧消去，冻结命题未证。下一步在更大的分母上保留分子求和，检验乘法大筛和特征的导子能否给出节省。
