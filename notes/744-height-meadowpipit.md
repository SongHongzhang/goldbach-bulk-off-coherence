# 744 · 每个左端只用一次线性因子，实高度的临界间隔

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightMeadowPipit.lean)

[743](743-height-waterpipit.md) 中逐行删去双合数项有损失。现在先合并每个左端的全部右端，**取消试除**，连小合数也保留。用同一对乘积，分别把二幂放在第二和第一坐标，可以在有限处精确读取目标，也可以在无穷处从上方逼近。下述间隔的必要性只对指定的二坐标构造成立。

## 1. 两种位置

采用 [733 第 1 节](733-height-jackdaw.md) 的合法三元组、步数 $`m`$、权 $`w=\lfloor N\log x\log y\rfloor`$、$`R=Nm`$，$`y=n-x,z=y+s`$。每个有合法步的奇左端 $`x`$ 有 $`r=r_x`$ 个合法步，记 $`W=rw`$。仍取 $`N=4X,H=\log N`$。用 [725](725-height-purplishjay.md) 的投影，$`A_x=e((T(x)/x)^2),B_y=e((T(y)/y)^3)`$，$`p_x`$ 是奇素数指示。写

```math
 U_x=(1+B_y)^W,\quad V_x=\prod_s(1+B_{y+s})^w,\qquad
 c_x=Wp_y,\quad s_x=w\sum_s p_{y+s}.
```

积与和限合法步。令 $`C=\sum_x c_x`$，则 $`D=\sum_x p_x(c_x-s_x)`$。根均为奇阶，故 $`U_x,V_x`$ 在二上方的赋值恰为 $`c_x,s_x`$，以二为底的共轭平均对数也分别等于这两个数。

**有限处。** 取 $`M_x=W+1`$，作代数整数

```math
 Z_x=(1-A_x)U_x+2^{M_x}V_x .
```

素数左端第一项消失，合数左端 $`1-A_x`$ 在二上方为单位，第一项赋值至多 $`W`$，严格小于第二项。故任意二上方处都有

```math
 \nu\left(\prod_x Z_x\right)=C-D+\sum_x p_x M_x .
```

在只用 $`0\le c_x,s_x\le W`$ 且要求严格分离的条件下，这是最小整数间隔。直接在无穷处用同一放置会放大第二项。

**无穷处。** 交换二幂所在的位置，并保留两个坐标。给定 $`b=b(X)\ge0`$，置 $`l_x=\lceil bW\rceil`$，令

```math
 Y_b=\bigotimes_x\left(2^{l_x}(1-A_x)U_x,\ V_x\right),
 \qquad h_2(Y)=\mathbb E_\sigma\log_2\|\sigma Y\|_{\rm F}.
```

这里用全嵌入均值，按 Frobenius 范数乘性可逐向量求和。令

```math
 E_b=h_2(Y_b)-\sum_x(1-p_x)l_x-C+D .
```

**纸面定理。** $`E_b\ge0`$，且

```math
 \boxed{\quad E_b/(Rn)=o(1)\ \text{一致成立}
 \quad\Longleftrightarrow\quad b-2\log_2 H\longrightarrow+\infty .\quad} \qquad (1)
```

## 2. 误差来自一个正部

素数左端的高度精确为 $`s_x`$。在合数左端提出第一坐标的绝对值。其对数均值为 $`l_x+c_x+\mathbb E\log_2|1-A_x|`$，末项非负且至多一，由非零代数整数的范数及三角不等式。其余为 $`\frac12\log_2(1+2^{2u})`$ 的均值，其中 $`u`$ 是第二坐标与第一坐标的绝对值比的对数。这个函数介于正部 $`u_+`$ 和 $`u_++1/2`$ 之间。因此

```math
 E_b=\sum_{x\ {\rm composite}} W\,\mathbb E
 \left(L_x-b-f(B_y)\right)_++O(XH),\qquad
 L_x=\frac1r\sum_s f(B_{y+s}),\qquad f(z)=\log_2|1+z| . \qquad (2)
```

式中根随同一嵌入变化。取整及 $`\log_2|1-A_x|`$ 的误差按正部的 Lipschitz 界控制，非一根的阶至多 $`N^2`$。整个式子没有将有向差换成绝对值。

## 3. 真实移位下的双侧界

$`L_x\le1`$。另一方面，因 $`y`$ 为奇数、$`s`$ 为带符号二幂，$`(y,y+s)=1`$。给定 $`B_y`$ 的共轭像后，每个 $`B_{y+s}`$ 仍各自均匀遍历共轭像，由中国剩余定理可见。不要求移位之间独立。因此 $`\mathbb E(L_x\mid B_y)\ge0`$。由凸性，(2) 中单个期望夹在

```math
 \mathbb E(-b-f(B_y))_+\quad\text{与}\quad
 \mathbb E(1-b-f(B_y))_+
```

之间。素数 $`y`$ 对这两式均贡献零。按 725 的分母重数，合数中约分分母 $`d_y<X^{1/2}`$ 的只有 $`O(X^{1/2}H^2)`$ 个，每项正部 $`O(H)`$，归一后可略。

其余根阶 $`q=d_y^3\ge X^{3/2}`$，共轭参数在任意弧内的比例与弧长之差为 $`O(2^{\omega(q)}/\varphi(q))=O(X^{-1})`$，由容斥和除数界。对 $`a\ge-1`$，

```math
 \mathbb E(-a-f(B_y))_+
 =I(a)+O(H/X),\qquad
 I(a)=\int_0^1(-a-f(e(t)))_+\,dt\asymp 2^{-a}.
```

这是对正部逐层积分。每层为一段弧，$`|1+e(t)|`$ 与到半整数的距离同阶，离散值在 $`O(H)`$ 层后全空，连续尾可取小于 $`X^{-1}`$。

上界用 $`\sum W\ll Rn H^2`$。下界只取 $`n/3\le x\le2n/3`$，除去素数端和小分母仍有 $`\gg n`$ 个奇下标，且 $`r=m,W\asymp RH^2`$。因此归一误差介于两个正绝对常数倍的 $`H^2 2^{-b}`$ 之间，允许两端各加 $`o(1)`$。得 (1)。

**回到 [712](712-height-magpiejay.md)。** 若能独立给出

```math
 \frac{M_n}n+\frac{h_2(Y_b)-\sum(1-p_x)l_x-C}{Rn}\le1/2304 ,
```

即可推出原题。左边超过所需主项的量恰是 $`E_b/(Rn)`$。以上只控制了这个量，尚未给出高度上界。下一步在临界窗内核算精确损失，须处理共享嵌入下多个移位的相关性。

Lean 核整数选择、正部、凸性、互素和传递方向。有限实验核 4,088 个零一配置及 3,926 次小奇数模上的条件平均比较。
