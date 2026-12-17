# 588 · 一对固定的二值端点表，所有偶数只改变反射

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightFairywren.lean)

[587 式 (3)](587-height-turaco.md) 有两个固定卷积。利用这一点，可以将幂移位全部放在左端。所得矩阵的两端各自只有一和二，各占一半。整个尺度的矩阵共用这两个对角因子。与 [538](538-height-robin.md) 按步长选择留边和 [582](582-height-stonechat.md) 对每条边独立标记相比，这里连每个端点的标记也只取一次。

## 1. 同时读数

取 $`X`$ 为二的幂，$`X\le n<2X`$，$`n`$ 偶。冻结移位数 $`L=L(n)`$ 在此范围不变。设 $`\mathcal D f(r)`$ 为 $`f(r)`$ 减去其在 $`r\pm2^{j+1},\ 0\le j< L`$ 上的均值。写

```math
 C=G*G+2F*G_*,\qquad H_0=\log(4X),\quad M=8X,\quad d=4M .
```

**纸面定理。** 存在两个固定的 $`d`$ 阶对角矩阵 $`A,B`$，对角元为一或二，相距 $`d/2`$ 的两元之积为二。令

```math
 T_n=A\Pi_n B,\qquad
 \Pi_n(i,j)=[i+j\equiv2(n+X)\bmod d],\qquad
 R_n=\mathrm{rank}_{\mathbb F_2}(T_n\bmod 2).
```

则对全部这些中心同时有

```math
 \boxed{\mathcal D C(n)=H_0^2(4R_n-d)+O(H_0^2\sqrt{X\log X}).} \qquad (1)
```

按 [200](200-sum-pivot.md) 把每条边赋予单独颜色，放在 $`0,1/2,1`$。尺度一、素数二处的局部值为 $`P_n`$，则

```math
 e^{P_n}=d/2+R_n/4,\qquad
 \|T_n\|_{\rm F}^2=4d+9R_n,\qquad |\det T_n|=2^d. \qquad (2)
```

第一式也可直接用[距离一的矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L269)。因支撑是匹配，非零元一、二、四的个数分别为 $`R_n,d-2R_n,R_n`$。两端标记的边际计数已经固定，单独知道任一端的一二比例没有给出方向。

## 2. 一次选择两端

将 $`G,F,G_*`$ 限于 $`[1,3X]`$，其余处补零。三个函数在零与 $`H_0`$ 之间，因为不同素因子的乘积整除端点。定义两组函数

```math
 (f_0,g_0)=(G/(2H_0),G/H_0),\qquad
 (f_1,g_1)=(F/H_0,G_*/H_0).
```

对 $`0\le r,s< M`$、$`c=0,1`$，独立取正负一的符号，均值为

```math
 \mathbb E a_{2r+c}=\mathcal D f_c(r-X),\qquad
 \mathbb E b_{2s+c}=g_c(s+c).
```

后半段由 $`a_{i+2M}=-a_i,\ b_{i+2M}=-b_i`$ 补齐。正号取对角元一，负号取二。令 $`j(i)`$ 为反射列号。两个半段给出相同的乘积和，故

```math
 4R_n-d=\sum_i a_i b_{j(i)}=2\sum_{0\le i<2M}a_i b_{j(i)}.
```

若 $`i=2r+c`$，对应列在第一半时为 $`2(n+X-r-c)+c`$。若 $`n+X-r-c<0`$，折回第一半会给右函数自变量 $`M+n+X-r>3X`$，均值为零。另一端没有上溢。左函数的全部平移支撑都在 $`0\le r< M`$ 内。由此

```math
 \mathbb E(4R_n-d)=
 2\sum_{c=0}^1\sum_r\mathcal D f_c(r-X)g_c(n+X-r)
 =\mathcal D C(n)/H_0^2.
```

最后一步对每个偏移 $`j`$ 换元 $`x=r-X+j`$，另一端即 $`n+j-x`$。

固定 $`n`$，反射在模 $`2M`$ 下仍为置换。第一半的各乘积使用互异的左位和互异的右位，故独立。按 [538 第 3 节](538-height-robin.md) 的有界变量指数估计，取足够大的常数倍 $`\sqrt{X\log X}`$ 作误差，单中心失败概率至多 $`X^{-3}`$。对全体中心取并即得 (1)。不要求不同中心的读数独立。

## 3. 有向下界

固定一对同时成功的表。由 [576 第 3 节](576-height-fantail.md) 与 587，以下仍是待证的充分条件

```math
 \boxed{H_0^2(4R_n-d)\ge\mathcal D A_4(n)
 -n(\mathfrak S(n)-a_0(n)+1/2304).} \qquad (3)
```

式 (2) 的原始范数可以换算 (3)。能否允许整可逆换基后再读范数，需要另证。注意 $`0\le C(v)\le9XH_0^2`$，故由 (1)，$`|4R_n-d|\le10X`$ 对充分大的尺度成立。下一步在这一整段秩范围内检验一、二、四的 Smith 形能否具有相同的最小平方范数。特别要区别逐个中心换基和整批中心共用一套换基。

Lean 核验符号期望代数、反射与平移、两半同余、配平、局部读数、原始高度和有向预算。抽样、浓缩、张量解释及整体归约为纸面证明。
