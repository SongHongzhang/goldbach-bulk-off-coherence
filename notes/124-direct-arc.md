# 124 · 全部截断尺度上的中心配对系数

2026-12-14 · [题面](../README.md) · [离散比较](119-uniform-shift.md) · [实部估计](123-sharp-shift.md) · [Lean](../lean/DirectArc.lean)

沿用 123 的记号，$`H=\log n,\ h=\log H,\ Y=\log Q,\ S=\mathfrak S(n)`$。记 $`R_w(n)`$ 为题面素数集上的有序中心配对对数加权和。对所有充分大的偶数和全部 $`t\ge1`$，有纸面估计

```math
 \begin{aligned}
 [w_t(HF)]+[w_t(K_c)]
 &=[G_s]+\frac{t^2}{H^2+t^2}\frac{R_w(n)}n\\[3pt]
 &\quad+O\left(\min(1,S/t,SY/t^2)+1/t+\sqrt{h/H}\right).
 \end{aligned}\qquad (1)
```

当 $`t=H`$ 时，真实中心配对贡献一半。这里 $`w_t(x)=t^2x/(x^2+t^2)`$。在 $`1\le t\le Y`$ 上恢复 123 的误差。本篇绕过 110、113 的外部子群指数和输入。用到的小模数素数分布、筛估计和算子论仍属纸面证明。

## 1. 两个独立移位的局部矩阵

先证 $`\|K_s J\|\ll1`$。第 121 篇只考察两端都在中心基中的压缩，这里允许输出在整个素数空间内。对固定移位 $`s`$，写 $`c=n+s`$。按 [117 第 2 节](117-center-model.md) 把输入端的素数和换成单位类平均，分母 $`q\le Q`$ 留下连续因子 $`\Phi_{Q/q}((c-x)/n)`$，算术因子为 $`\mathbb E_y c_q(x+y-c)e_d(y)`$。前者一致有界且总变差为 $`O(\log(2Q))`$。后者只在 $`q`$ 平方自由时非零。

平方后取另一独立移位 $`s'`$。对输出端先将 $`H/n`$ 的素数权放大到 $`3(\log x)/n`$，再换成单位类平均。所需模数至多 $`Q^2`$，系数、连续因子的变差及项数都是 $`H`$ 的固定次幂。由 [111 第 2 节](111-arc-degree.md) 的 Siegel–Walfisz 与分部求和，对单位输入总误差可取 $`O(H^{-2})`$。以下对每一对分母先取局部均值，再取绝对值，丢掉两个分母的大小限制。

在模 $`p`$ 的单位类 $`X`$ 上写 $`g=(1-p\mathbf1_{X=c})/(p-1)`$。输入为常数时，分母不取或取 $`p`$ 的输出分别是 $`1,g`$。若 $`p\nmid n`$，输入为 $`e_p`$ 时不取 $`p`$ 给出零，取 $`p`$ 给出

```math
 U=\frac p{(p-1)\sqrt{p-2}}
 \left(1-\mathbf1_{X=c}-(p-1)\mathbf1_{X=s}\right).
```

这是因为配对端 $`c-X`$ 要为单位，且它命中 $`n`$ 当且仅当 $`X=s`$。用撇号表示第二个移位。故对系数绝对值所用的矩阵上界是下列矩阵的张量积乘绝对常数，

```math
 M_p=\begin{pmatrix}
 1+|\mathbb E g|+|\mathbb E g'|+|\mathbb E gg'|&
 |\mathbb E U'|+|\mathbb E gU'|\\[3pt]
 |\mathbb E U|+|\mathbb E Ug'|&|\mathbb E UU'|
 \end{pmatrix}.
```

$`p\mid n`$ 时只保留左上角。令

```math
 D_0=cc'(s-s')(c-s')(c'-s).
```

若 $`p\nmid D_0`$，左上元为 $`1+O(p^{-2})`$，非对角元为 $`O(p^{-3/2})`$，右下元为 $`O(1/p)`$。确实，$`\mathbb E U=O(p^{-3/2})`$，而 $`U'(c)=O(p^{-1/2})`$，两个幅度为 $`O(\sqrt p)`$ 的特殊类互斥。若 $`p\mid D_0`$，左上元至多 $`1+O(1/p)`$。分两种情况。

- 当 $`s=s'\bmod p`$，右下元至多 $`1+O(1/p)`$，因为 $`U(s)^2=p^2(p-2)/(p-1)^2`$ 且其余值的平方为 $`O(1/p)`$。两非对角元仍为 $`O(p^{-3/2})`$。
- 当 $`s\ne s'\bmod p`$，右下元仍为 $`O(1/p)`$，非对角元可能达到 $`O(p^{-1/2})`$。对两侧向量用 $`2z|ab|\le2z^2|a|^2+|b|^2/2`$，用右下元的空余吸收第二项。非例外素数的非对角元也可这样处理。

因此 $`\|M_p\|\le1+C/p^2+C\mathbf1_{p\mid D_0}/p`$，有限个小素数放大常数即可。对 $`s=s'`$ 的事件用 $`h^{O(1)}`$ 的乘积界，概率为 $`1/(2L)`$。其余情形 $`D_0`$ 的五个因子非零，每个固定次碰撞乘积有界均值。对含两个移位的差先固定其中一个，再用 [108 第 1 节](108-split-spectrum.md) 的尾估计。由 Hölder 得 $`\mathbb E_{s,s'}\prod_p\|M_p\|\ll1`$，证明了所需界。这里乘积只取 $`p\le Q`$。

## 2. 把配对端点单独拿出来

令 $`C`$ 为 $`x+y=n`$ 的反射矩阵，$`P=C^2`$ 是配对端点投影。由题面分解和 Parseval，

```math
 HF=HC+G+E_0,\qquad
 G=K_s-D-K_c,\qquad \|E_0\|\ll 1/H.
```

由 [106 式 (2)](106-critical-band.md) 得 $`\|K_s-K_c\|\ll h`$。中心二元上界筛如 [108 第 1 节](108-split-spectrum.md)，用两根 $`0,n`$，得到 $`\|Pu\|^2\ll S/H`$。在这些端点上，若 $`p\le Q`$ 且 $`p\nmid n`$，不可能有 $`x=n\bmod p`$，否则素数 $`n-x>n^{1/3}`$ 被 $`p`$ 整除。故 $`e_d(x)=\sqrt{m_d/S}`$。用 117 的 $`\sum m_d\ll Y`$ 得

```math
 |PJ a|\le C_1\sqrt{Y/S}\,\|a\|Pu,\qquad \|PJ\|\ll\sqrt{h/H}.
```

又由 $`D`$ 逐项非负及 108 式 (2)，

```math
 \|DPu\|^2\le\langle Pu,D^2u\rangle\ll\sqrt{S/H}.
```

因此 $`\|GPJ\|+\|GPu\|+\|GCu\|\ll1`$，这里用 $`0\le Cu\le3 Pu`$ 以及 $`1\ll S\ll h`$。

## 3. 用二次式计算预解式的实部

对实对称矩阵 $`X`$ 和复向量 $`b`$，记

```math
 \mathcal L_X(b)=\Re\left(b^{\mathsf T}(X+it)b-2it\,u^{\mathsf T}b\right).
```

用普通转置。精确解 $`b_X=it(X+it)^{-1}u`$ 给出 $`\mathcal L_X(b_X)=[w_t(X)]`$。由于一次项消失，令 $`e=(X+it)b-it u`$，则

```math
 \mathcal L_X(b)-[w_t(X)]=\Re\big(e^{\mathsf T}(X+it)^{-1}e\big),
 \qquad |\mathcal L_X(b)-[w_t(X)]|\le\|e\|^2/t .
```

取 $`A=-B,\ f=A(A+it)^{-1}v,\ b=J(v-f)`$，其中 $`B,v`$ 如 119。对 $`X=G`$，误差向量为 $`(GJ-JA)(v-f)`$，范数有界。中心项用 119 式 (3)，移位主弧用第 1 节，真实移位用 116 式 (2) 和 119 式 (6)，后者只需 $`\|(A+it)^{-1}v\|\le1/t`$。这些论证对全部 $`t\ge1`$ 都成立。同时 $`\|Gb\|\ll1+Y`$。

对 $`X=HF`$ 改取

```math
 b'=(1-P)b+b_c,\qquad b_c=it(HC+it)^{-1}Pu .
```

其中 $`b_c`$ 是 $`Pu,Cu`$ 的线性组合，两个系数模长至多 1，由反射矩阵在端点上平方为 1 即得。记 $`\delta=b'-b`$，上节给出 $`\|\delta\|\ll\sqrt{h/H},\ \|G\delta\|\ll1`$。新误差向量等于旧误差向量加上

```math
 it\,P J f + G\delta + E_0 b' .
```

因 $`t\|f\|\le\|Bv\|\ll Y`$，其范数仍有界。比较两次二次式时，$`G`$ 项变化至多 $`O((1+Y)\sqrt{h/H})`$。还可以去掉 $`Y`$，如下所示。

由于 $`Gb=JA(v-f)+O(1)`$，在交叉项中只需估计 $`\delta^{\mathsf T}PJA(v-f)`$，它至多为 $`O(Yh/H)`$。截平项为 $`O(1/H)`$。余项在端点外完全相同，端点上新值恰为 $`[w_t(HC)]`$，旧值满足

```math
 \left|\Re\left(it\left((PJf)^{\mathsf T}PJf-\|Pu\|^2\right)\right)\right|
 \ll (h/H)t\|f\|^2\ll hY/H
```

其中用到 $`\|f\|\le1`$。又 $`HC`$ 的非零特征值仅为 $`\pm H`$，且 $`[HC]=R_w(n)/n`$，因此

```math
 [w_t(HF)]-[w_t(G)]
 =\frac{t^2}{H^2+t^2}\frac{R_w(n)}n
 +O(1/t+\sqrt{h/H}).\qquad (2)
```

## 4. 在大尺度上补足移位估计

用 $`\bar b`$ 作为 $`X=K_c`$ 的测试向量，由 119 式 (3) 误差向量有界。因为 $`b,\bar b`$ 共轭，两个二次式中含 $`it`$ 的部分取实部后相消，中心主弧也相消。因此对所有 $`t\ge1`$，

```math
 [w_t(G)]+[w_t(K_c)]
 = [G_s]-2\langle u,G_s J\Re f\rangle
 +\Re(f^{\mathsf T}J^*G_sJ f)+O(1/t).
```

$`t\le Y`$ 时用 123 前两节和 119 式 (5)，不需要 123 第 3 节用过的全空间移位范数。若 $`t\ge Y`$，则 $`\|f\|\ll\sqrt{SY}/t`$，$`\|\Re f\|\ll Y\sqrt{SY}/t^2`$，后者用 $`\Re f=A\Re((A+it)^{-1}v)`$。二次项由 120、121 界为 $`O(SY/t^2)`$。按 123 式 (2)，在 $`1\le z\le Y`$ 上，实部对应函数在 $`E_z^c`$ 上的二范数至多 $`C z\sqrt{SY}/t^2`$。仍用该篇式 (3) 按首次命中分段，至 $`Y`$ 截止，末段用全实部范数。总量为 $`O(SY/t^2)`$，因为各段至多贡献 $`C S\sqrt{zY}/t^2`$。121 的近似误差乘上 $`\|\Re f\|`$ 也在此界内。结合 (2) 及常数界即得 (1)。

## 5. 核验范围

[DirectArc.lean](../lean/DirectArc.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.DirectArc.variational 核验复对称双线性型的二次余项，remove 核验删去端点的有限和恒等式，linear、cross、reflect 核验局部平方、交叉项和反射的标量乘子。其余为纸面推导。

(1) 分出了真实配对数，但没有独立估计左端的符号。让 $`t`$ 趋向无穷只会回到带截平误差的全圆恒等式。还需控制 $`R_w(n)/n-[K_c]+[G_s]`$ 的单侧偏差。
