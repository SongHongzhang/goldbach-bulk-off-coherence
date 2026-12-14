# 128 · 当所有小素数都整除中心时

2026-12-14 · [题面](../README.md) · [离散中心](119-uniform-shift.md) · [绝对矩](125-spectral-shift.md) · [Lean](../lean/Primorial.lean)

固定 $`0< c<1`$，设 $`n`$ 被所有 $`p\le cH`$ 的素数整除，其中 $`H=\log n,\ h=\log H`$。这样的偶数有无穷多个，例如取连续素数从 2 起的乘积，应用素数定理。这个族上 127 的 $`S_T/T`$ 在 $`T=h`$ 处没有趋于零。本篇给出 [125](125-spectral-shift.md) 的常数误差在此族上的纸面公式。

用 119 的 $`B,v,J`$，定义

```math
 a=v^{\mathsf T}Bv,\qquad b=\|Bv-av\|,\qquad w=(Bv-av)/b.
```

下文证明 $`b>0`$。记 $`D`$ 为真实移位矩阵，$`u=Jv`$，置

```math
 \begin{gathered}
 d_{00}=[D],\qquad d_{01}=u^{\mathsf T}DJw,\qquad d_{11}=(Jw)^{\mathsf T}DJw,\\[3pt]
 C_2=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),\qquad
 \alpha=3-2\log 2,\qquad \beta=\sqrt{4\log 2-5/2}.
 \end{gathered}
```

对上述充分大的 $`n`$，有

```math
 \begin{aligned}
 &[|HF|]-R_w(n)/n-[|K_c|]\\[3pt]
 &\quad=\frac{\alpha(\alpha^2+6\beta^2)(d_{00}-2C_2)
       +8\beta^3 d_{01}-2\alpha\beta^2 d_{11}}
       {(\alpha^2+4\beta^2)^{3/2}}+O_c(1/h).\qquad (1)
 \end{aligned}
```

三个配对量都有界。公式保留了移位端点与中心预测之间的相关性。处理中间的绝对值时，两个相反符号的特征值允许直接作线性插值。

## 1. 秩二近似

写 $`Y=\log Q=2h+O(1),\ S=\mathfrak S(n)`$，并令 $`F(t)=S\Pr(\log a'\le t)`$，其中 $`a'`$ 按 119 的中心除数分布抽取。用 $`f_d=\prod_{p\mid d}(p-2)^{-1}`$，$`d`$ 遍历与 $`n`$ 互素的平方自由数。则

```math
 B_{ed}=\sqrt{f_e f_d}\,F(Y-\log(ed)),\qquad
 \sum_d f_d F(t-\log d)=t+O(1)\quad(t\ge0).
```

第二式为 [117 式 (2)](117-center-model.md)。因此 $`F(t)\le t+O(1)`$，且对 $`0\le t\le h+O_c(1)`$ 有 $`F(t)=t+O_c(1)`$。事实上，后一范围的非平凡 $`d`$ 只能是 $`cH< p\ll_c H`$ 的素数，余下自变量有界。下文负自变量处 $`F`$ 为零。

当 $`e,d>1`$ 时，非零矩阵元要求两者都是 $`(cH,Q/(cH)]`$ 内的素数，且 $`F(Y-\log(ed))=O_c(1)`$。故该块的范数至多 $`C_c\sum_{cH< p\le Q/(cH)}1/(p-2)\ll_c1/h`$。令 $`B_0`$ 为将这一块置零后的矩阵，则 $`B_0`$ 在 $`v,w`$ 张成的平面上为

```math
 \begin{pmatrix} a&b\\ b&0\end{pmatrix},
 \qquad \|B-B_0\|\ll_c1/h .
```

为求两项系数，用卷积式在 $`t=Y`$ 计算 $`Y-a`$，另计算 $`b^2=\sum_{d>1}f_d F(Y-\log d)^2`$。其中合数 $`d`$ 只能含两个大小为 $`O_c(H)`$ 的素数，贡献均为 $`O_c(1/h^2)`$。素数项可用 $`Y-\log p+O_c(1)`$ 替换 $`F`$。把下限改成 $`H`$，补回 $`p\mid n`$，再把上限改成 $`H^2`$，一次与二次和的代价分别为 $`O_c(1),O_c(h)`$。这里用到 $`\sum_{p\mid n,\ p>cH}1/p\ll_c1/h`$，由 $`\sum_{p\mid n}\log p\le H`$ 即得。由 Mertens 素数倒数和的 $`O(1/\log x)`$ 误差与分部求和，

```math
 \begin{aligned}
 Y-a&=h\int_1^2(2-t)\,\frac{dt}t+O_c(1),\\[3pt]
 b^2&=h^2\int_1^2(2-t)^2\,\frac{dt}t+O_c(h).
 \end{aligned}
```

所以 $`a=\alpha h+O_c(1),\ b=\beta h+O_c(1)`$。第二个积分严格为正。

## 2. 在两个特征值上插值

令 $`A_0=-B_0`$，取上述平面内的实正交单位特征向量 $`e_i`$，对应特征值 $`\lambda_i=(-a\pm\sqrt{a^2+4b^2})/2`$。二者异号且绝对值均与 $`h`$ 同阶。取

```math
 X=HF,\quad Z=-K_c,\quad x_i=(1-P)Je_i,\quad y_i=Je_i,\qquad P=C^2 .
```

有 $`\|(X-\lambda_i)x_i\|+\|(Z-\lambda_i)y_i\|\ll_c1`$。中心用 119 式 (3) 和第 1 节。移位主弧用 124 第 1 节，真实移位用 [116 式 (2)](116-shift-basis.md)，其中 $`F_3(d)`$ 一致有界，因为 $`d\le Q`$ 至多含两个大于 $`cH`$ 的素因子。去掉 $`PJe_i`$ 后 $`HC`$ 项为零，其余改动用 [124 第 2 节](124-direct-arc.md) 的 $`\|GPJ\|\ll1,\ \|PJ\|\ll\sqrt{h/H}`$。

对每一对指标，取直线 $`l_{ij}(t)=m_{ij}t+k_{ij}`$ 插值 $`|\lambda_i|,|\lambda_j|`$，重合时用切线。则 $`|m_{ij}|\le1,\ |k_{ij}|\ll h`$，且

```math
 \big||t|-l_{ij}(t)\big|\ll_c h^{-1}|t-\lambda_i||t-\lambda_j|.
```

异号时，在每个半轴从同侧插值点算起，斜率差至多 2，到另一点的距离至少为常数倍的 $`h`$。切线时同侧误差为零，异侧用 $`2|t|\le 2|t-\lambda_i|`$。对谱分解用 Cauchy，得到

```math
 x_i^{\mathsf T}|X|x_j=x_i^{\mathsf T}l_{ij}(X)x_j+O_c(1/h)
```

及 $`Z,y_i`$ 的同式。顺带得到 $`X`$ 对 $`(1-P)u`$ 及 $`Z`$ 对 $`u`$ 的低谱质量在 $`|t|\le c_0 h`$ 上均为 $`O_c(h^{-2})`$，取足够小的 $`c_0>0`$，因为各残差的平方范数有界。

两式相减。常数项的差至多 $`C h\|PJ\|^2`$。对一次项，$`HC`$ 精确消失，把 $`G`$ 两端的 $`x_i`$ 换回 $`y_i`$ 的代价为 $`O_c(h\sqrt{h/H})`$，因为 $`\|G y_i\|\ll_c h`$ 和 $`\|GPJ\|\ll1`$。截平项为 $`O(1/H)`$。故一次项的差是 $`m_{ij}e_i^{\mathsf T}M e_j+O_c(1/h)`$，其中 $`M=J^*G_sJ`$。

最后补回中心端点。将 $`Pu`$ 拆成 $`u_\pm=(P\pm C)u/2`$。由 124 第 2 节 $`\|DPu\|\ll(h/H)^{1/4}`$，$`0\le Cu\le3Pu`$，主弧差范数为 $`O(h)`$，因此

```math
 \|(|X|-H)u_\pm\|\le\|(X\mp H)u_\pm\|
 \ll h\sqrt{h/H}+(h/H)^{1/4}.
```

因 $`Pu`$ 与 $`(1-P)u`$ 正交，补回的贡献是 $`H\|Pu\|^2+O(1/h)=R_w(n)/n+O(1/h)`$，末步用 125。写 $`v_i=\langle v,e_i\rangle`$，于是 (1) 左端等于

```math
 \sum_{i,j}v_i v_j m_{ij} e_i^{\mathsf T}M e_j+O_c(1/h).\qquad (2)
```

## 3. 计算两个方向上的移位量

本族还有 $`\|J^*K_sJ-2C_2 vv^{\mathsf T}\|\ll_c1/h`$。说明如何在 [121](121-shift-tail.md) 中去掉这里需要的对数损失。

- 每个非平凡位都来自 $`p>cH`$。对每个移位，$`V(s)\ll_c1`$，因为奇素数碰撞只可能在 $`p>cH`$ 发生，而 $`|(n+s)(n-s)|\le n^2`$。常数元的预测 $`\prod a_p=2C_2+O_c(1/h)`$，因为碰撞素数倒数和为 $`O_c(1/h)`$。121 第 3 节的分母截断在首行只付 $`O_c(1/Y)`$，这里 $`\sum_{p\mid n+s}(\log p)/p\ll_c1`$。
- 对非平凡行 $`d`$，直接用 121 的逐项绝对矩阵 $`A_s`$ 控制带截断的矩阵，连续乘子一致有界，素数分布误差可忽略。由该篇式 (2) 及指数间距，大公因数事件外行和为 $`O_c(d^{-1/8})`$，事件内用 $`O_c(1)`$，比例为 $`O_c(1/h)`$。首行除常数元外的绝对和至多 $`C_c\sum_{p>cH}p^{-3/2}`$，由局部非对角元的乘积展开即知。取对称行和界得证。

因此 $`M`$ 压到 $`v,w`$ 平面上为

```math
 M_2=\begin{pmatrix}2C_2-d_{00}&-d_{01}\\ -d_{01}&-d_{11}\end{pmatrix}
 +O_c(1/h).
```

各项有界由 [120](120-reciprocal.md) 即得。

## 4. 写出差商的系数

(2) 的双和就是 $`|A_0+tM_2|`$ 在 $`v,w`$ 平面上的左上元于 $`t=0`$ 的导数。事实上，记绝对值矩阵为 $`U(t)`$，在特征基下微分 $`U(t)^2=(A_0+tM_2)^2`$ 得

```math
 (|\lambda_i|+|\lambda_j|)U'_{ij}(0)
 =(\lambda_i+\lambda_j)(M_2)_{ij}.
```

两边的系数之比恰为 $`m_{ij}`$。可微性及直接计算都来自下式。若实对称二阶矩阵 $`L`$ 的行列式为负，则

```math
 |L|=\frac{L^2-(\det L)I}{\sqrt{(\mathrm{tr}\, L)^2-4\det L}},
```

逐个特征值代入即知。令 $`L`$ 的两个对角元为 $`-a+tx,tz`$，非对角元为 $`-b+ty`$。左上元的导数为

```math
 \frac{-a(a^2+6b^2)x-8b^3 y+2ab^2 z}{(a^2+4b^2)^{3/2}} .
```

代入第 3 节的三个矩阵元，并以 $`\alpha,\beta`$ 替换 $`a/h,b/h`$，即得 (1)。

## 5. 核验范围与缺口

[Primorial.lean](../lean/Primorial.lean) 在 [009](009-marks.md) 的环境严格通过，公理不超出标准三项。BOC.Primorial.traceRule、mixed、direction 核对二阶矩阵平方与导数分子，gap、interpolate、low 核对谱间隔、异号插值余项与低谱的标量界。其余为纸面推导。

公式 (1) 描述的是绝对一阶矩。带符号一阶矩中的真实移位量仍是 $`d_{00}`$。即使在本族上，也尚未给出足以解决题面的 $`R_w(n)/n-[K_c]+[G_s]`$ 下界。
