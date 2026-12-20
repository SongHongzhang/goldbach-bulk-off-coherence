# 827 · 两端素性相同时计一，主弧能承担的试除宽度

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepWidth.lean)

[826](826-height-stepswitch.md) 表明，邻点矩阵相同也可能漏掉一整批中心位置。现在回到真实素性。中心和邻点各用一个对角整数矩阵。条目只须把两端指示相加再减一。它的秩会把两端同为合数的情形也算进去。下面确定这个误差能由题定主弧截尾吸收的最大宽度量级。

## 1. 计数与方向

设 $`X`$ 为二幂，$`X\le n< 2X`$ 为偶数，沿用 [742](742-height-treepipit.md) 的记号

```math
 H=\log(4X),\quad h=\log H,\quad k=\log h,\quad t=\log k,\quad
 L=ht/k,\qquad w=\sqrt X e^{-d},\quad 0\le d\le H/8 .
```

本篇 $`L`$ 只用于宽度。$`\mathbb A_s`$ 为题定正负二幂步平均。保留 $`[3,3X]`$ 的全部奇素数和无不超过 $`w`$ 的素因子的奇合数。因 $`w^3>3X`$ 最终成立，合数恰为两个大于 $`w`$ 的素数之积。允许平方。

对每个和数 $`v`$，按两个位置都保留的有序候选 $`x+y=v`$ 分配对角坐标。两端的真素数指示为 $`a,b`$。令

```math
 Z_d(v)=\mathrm{diag}(a+b-1),\qquad \rho_d(v)=\mathrm{rank}\,Z_d(v).
```

放在相距一的两点上，可逐坐标将固定列 $`(-1,1,1)^t`$ 用行 $`(1,a,b)`$ 作整映射，另一点不动，再取直和。每个非零元是单位，故任意域的秩、实平方范数、几何值和任意有限处局部值的指数都给出 $`\rho_d(v)`$，零阵按指数为零处理。局部值按 [818 第 2 节](818-height-stepport.md)。秩等式来自

```math
 (a+b-1)^2=ab+(1-a)(1-b).
```

只把对角元相加，会得到 $`ab-(1-a)(1-b)`$ 的总和，如 [743](743-height-waterpipit.md) 的单端因子。那样双合数与截尾在下文的误差中同号，不能彼此抵消。

记 $`\mathfrak S`$ 为 [004](004-truncation.md) 的完整奇异级数，令

```math
 S_n=\mathfrak S(n)-\mathbb A_s\mathfrak S(n+s),\qquad
 D_{d,b}(n)=\frac{H^2}n\left(\rho_d(n)-\mathbb A_s\rho_b(n+s)\right)-S_n .
```

这里第二个下标 $`b`$ 表示邻点另选的宽度，与块内指示无关。固定任意 $`b=b(X)=o(H)`$，$`b\ge0`$。对 $`d=d(X)`$ 有

```math
 \boxed{D_{d,b}(n)\le J(n)/n+o(1)\ \text{对全段偶数一致成立}
 \quad\Longleftrightarrow\quad d=o(H/\sqrt L).} \qquad (1)
```

因此在该范围内，证明下式就能推出原题。

```math
 \boxed{\text{待证}\qquad D_{d,b}(n)\ge -1/2304
 \quad\text{对每个充分大的偶数成立。}} \qquad (2)
```

例如中心可用 $`d=H/\sqrt h`$，邻点可用 $`b=H/\log h`$。比起 742 计入所有候选时的 $`o(H/L)`$，这里没有素数和半素数的混合项。

## 2. 充分性

用 [712 第 4 节](712-height-magpiejay.md) 的实际主弧差 $`M_n`$，令 $`T_n=S_n-M_n/n`$。取 [741](741-height-rockpipit.md) 的半素数对数权 $`E_d`$，置 $`B_d(v)=(E_d*E_d)(v)/n`$。由正交展开，

```math
 D_{d,b}(n)-J(n)/n=B_d(n)-\mathbb A_s B_b(n+s)-T_n+o(1). \qquad (3)
```

确实，712 已控制换掉素数幂、截平及补端点的费用。将所有配对的两对数乘积换成 $`H^2`$ 时，先舍小于 $`X/H^5`$ 的端点，归一损失 $`O(H^{-3})`$。其余相对误差 $`O(h/H)`$，而真素数对及双半素数的归一对数权各为 $`O(h)`$，分别由 [003](003-energy.md) 的两点筛及 741 式 (1) 得到。两种宽度均可用此换权。

由 741 和 004，

```math
 0\le B_d(n)\ll\mathfrak S(n)(d+1)^2/H^2,\qquad
 0\le\mathbb A_s B_b(n+s)\ll(b+1)^2/H^2=o(1).
```

由 742 第 1 节，$`T_n\ge-o(1)`$。若 $`\mathfrak S(n)\le3e^\gamma L`$，在 (1) 右边的宽度内 $`B_d(n)=o(1)`$。否则 $`n/\varphi(n)\ge\mathfrak S(n)>3e^\gamma L`$，由 [044 式 (2)](044-prime-tail.md) 取参数零与幂二，$`T_n\gg k^2`$。这时 $`B_d(n)=o(h/L)=o(k/t)`$，仍由截尾吸收。这里是单侧比较。

## 3. 同一批中心上的双半素数均值

沿用 742 第 2 节，

```math
 Y=\exp(2h(t-2)/k),\qquad W_0=\prod_{p\le Y}p .
```

在 $`W_0`$ 中至多删去一枚大于 $`h`$ 的素数得 $`W`$，尖括号表示在本段 $`W\mid n`$ 的均值。仍有

```math
 W/\varphi(W)\sim 2e^\gamma L,\qquad
 \langle |T_n|\rangle=o(1). \qquad (4)
```

需要把素数定理用到两个因子的范围。具体在 [490 第 1 节](490-height-kittiwake.md) 的进程估计中，以 $`X^{2/3}`$ 为基准规模，选出同一个可能的例外导子。模数上限仍远超过 $`W_0`$，因为 $`\log W_0=H^{o(1)}`$。若例外导子整除初积就删去它的一枚大于 $`h`$ 的素因子，存在性与 742 相同。这样每个模 $`W`$ 单位类内、$`X^{1/3}\le u\le 3X/w`$ 的素数对数权前缀为

```math
 u/\varphi(W)+O(u e^{-c\sqrt H}).
```

上限最终小于 $`4X^{2/3}`$。式 (4) 只用删因子的大小和个数，不要求与原文删去同一枚。

设 $`\kappa_d=\log((1+2d/H)/(1-2d/H))`$。一致有

```math
 \boxed{\langle B_d(n)\rangle=\frac W{\varphi(W)}\kappa_d^2+o(1).} \qquad (5)
```

对每个单位类 $`r`$ 和 $`0\le u\le 2X`$ 有

```math
 \sum_{x\le u,\ x\equiv r\bmod W}E_d(x)
 =\frac1{\varphi(W)}\int_0^u g_d(z)\,dz+O(Xe^{-c'\sqrt H}),
 \quad
 g_d(z)=\begin{cases}
 \log(\log(z/w)/\log w),&z\ge w^2,\\0,&z< w^2.
 \end{cases}
```

证明按 [740 第 2 节](740-height-carrioncrow.md) 先数有序因子再除二。固定一因子的单位类，另一类唯一。代换第二因子时，第一因子 $`p`$ 对应的上限为 $`u/p`$，下限为 $`w`$，非空时均在刚才的素数定理范围。误差按 $`u/p`$ 求和，最多多花对数幂。交换和与积分再代换第一因子，代价相同。求和所有类的损失 $`W=\exp(H^{o(1)})`$ 可吸入指数误差，平方项的修正至多 $`O(\sqrt X H)`$。这就给出前缀式，模一也成立。

固定 $`y`$ 且 $`E_d(y)>0`$，则 $`(y,W)=1`$。在 $`x\equiv-y\bmod W`$ 且 $`X\le x+y< 2X`$ 上对 $`E_d(x)/(x+y)`$ 分部求和，前缀误差只花 $`O(e^{-c'\sqrt H})`$。乘回 $`E_d(y)`$，再对 $`y`$ 用模一前缀。第二次可先固定积分变量 $`x`$，沿同一区间对 $`y`$ 分部求和。除以 $`X/W+O(1)`$ 后得到

```math
 \langle B_d(n)\rangle
 =\frac W{X\varphi(W)}
 \int_X^{2X}\frac1u\int_0^u g_d(z)g_d(u-z)\,dz\,du+o(1).
```

在 $`X/H^3\le z\le 2X`$，$`g_d(z)=\kappa_d+O(h/H)`$，截为零时仍成立。端部用有界性。乘回 $`O(L)`$ 后余项趋零，得到 (5)。

## 4. 必要性和边界

若沿子列 $`d\ge cH/\sqrt L`$，其中 $`c>0`$ 固定，则 $`\kappa_d\ge4d/H`$。由 (3) 至 (5)，

```math
 \left\langle D_{d,b}(n)-J(n)/n\right\rangle
 =\frac W{\varphi(W)}\kappa_d^2+o(1)
 \ge 32e^\gamma c^2-o(1).
```

故至少有一个真实中心的差不趋零。若 $`d\sim cH/\sqrt L`$，则 $`\kappa_d\sim4d/H`$，这个均值趋于 $`32e^\gamma c^2`$。这证明了 (1) 的必要性。这里比较的是一致趋零误差，未声称某个具体常数预算必然失败，也未证明 (2)。

**核验。** 一般推导为纸面证明。Lean 辅助核验零一指示、秩与迹的逐项差别、传递方向、临界常数和余量。有限实验取 $`X=64,128,256,512,1024`$，每段三个整数截点，核 213,493 个候选，2,976 组中心与移位差，45 组进程均值的求和次序。小样本直接使用素数与指定两因子集合，不套用渐近试除范围。

下一步保留条目对两端指示的仿射依赖，检验能否用同一有限处的局部值消去双合数，同时保留中心与邻点的不同权重。
