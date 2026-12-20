# 837 · 从两种权中扣去固定比例的共同能量

2026-12-20 · [题面](../README.md) · [Lean](../lean/HeightStepMass.lean)

[836](836-height-stepshift.md) 把整体取绝对值的障碍推到临界点外一段随 $`X`$ 缩小的区间。现在把这段的长度和归一后的积分下界都换成**固定正数**。证明还给出一个本原特征展开，下一步可在同一中心合并分子。

## 1. 结论和参数

沿用 [833](833-height-stepcross.md) 的 $`X,H=\log(4X),P,E_d,Z_i,t_i,W,\mathcal V`$，以及 836 的 $`A,B_*,D,F`$。特别地 $`Z_0=\widehat P`$，$`Z_i=\widehat E_{d_i}/\kappa_{d_i}`$。取 $`\eta>0`$ 只依赖 $`A`$ 且充分小，置

```math
 b=2(B_*+1)D\eta,\qquad \lambda=D/(4F).
```

对每个充分大的偶数 $`X\le n< 2X`$，任意有限组 $`t_i\in[A,B_*+b]`$ 和非负总和一的 $`w_{ij}`$，有

```math
 \boxed{\frac1{3XH}\int_{\mathcal V^c}W
 \left|\sum_{i,j>0} w_{ij}Z_i Z_j-Z_0^2\right|\,d\xi
 \ge\lambda\eta/2.} \qquad (1)
```

这里 $`\mathcal V`$ 仍是原辅助弧。证明将另取 $`R=\lfloor X^\eta\rfloor`$，令 $`\mathcal U_R`$ 是既约分数 $`a/q,\ q\le R`$ 的半宽 $`2R/X`$ 邻域并集。它们在圆上互不相交，且最终覆盖 $`\mathcal V`$。只用半宽 $`1/X`$ 也可取到固定比例。保留更大的半宽便于下一步估计补集。

## 2. 保留零点项的连续密度

本节与第 3 节允许 $`\exp(\sqrt H)\le R\le X^{10^{-6}}`$。置 $`T=R^{10},Y=X^{1/3}`$。对每一本原特征 $`\chi`$，导子 $`f\le R`$，含模一，记 $`P_\chi(x)=\sum_{2< p\le x}\chi(p)\log p`$，求和中 $`p`$ 取素数。由 [Thorner–Zaman，式 (1.1)–(1.2)、定理 2.6、推论 6.1](https://arxiv.org/pdf/2208.11123)，在导子和高度都至多 $`T`$ 的全族中，除可能一个简单实零 $`\beta_*`$ 外，零点 $`\rho=\beta+i\gamma`$ 满足

```math
 1-\beta\ge c_7/(2\log T),\qquad
 N(1-u,T)\ll T^{127u}\quad(0\le u\le1).
```

只保留严格进入这个窄区的例外，若其导子大于 $`R`$ 则本次没有例外项。令 $`b_\chi(z)`$ 依次为模一时的 $`1`$，例外特征时的 $`-z^{\beta_*-1}`$，其余为零。存在支撑在 $`[X^{1/4},3X]`$ 的函数 $`r_\chi`$，使

```math
 \boxed{\begin{aligned}
 P_\chi(x)&=\int_0^x(b_\chi+r_\chi)(z)\,dz+O(xR^{-9})\quad(Y\le x\le3X),\\\sum_\chi\|r_\chi\|_\infty&\ll \exp(-cH/\log R).
 \end{aligned}} \qquad (2)
```

下文 $`c>0`$ 表示可缩小的绝对常数。给出截断细节，以便 (2) 在恢复宽弧相位时仍可用。

对每个特征，依同文 (2.2)–(2.3) 在 $`2+it`$ 处估计得到 $`\sum_\rho(1+(t-\gamma)^2)^{-1}\ll H`$，其中 $`|t|\le T+2`$。选 $`\tau\in[T-1,T]`$，令正负两条水平边距零点纵坐标均 $`\gg1/H`$。再选 $`\sigma\in[2/3,3/4]`$，使它距 $`|\gamma|\le T+1`$ 的全部零点实部 $`\gg1/(TH)`$。这是分别避开 $`O(H)`$ 和 $`O(TH)`$ 个小区间。对数导数公式减去 $`2+it`$ 处的值，远于一的纵向差合计 $`O(H)`$，近处按所选距离估计。于是水平边 $`L'/L\ll H^2`$，左边 $`L'/L\ll TH^2`$，模一极点在三边上距离也足够。

对 $`-L'/L`$ 用截断 Perron 积分，从 $`1+1/\log x`$ 移到上述左边，得到

```math
 \sum_{j\le x}\Lambda(j)\chi(j)=[f=1]x-
 \sum_{\beta>\sigma,\ |\gamma|< \tau}\frac{x^\rho}{\rho}
 +O(xH^2/T+x^{3/4}TH^3).
```

截断误差在 $`x/2\le j\le2x`$ 内按 $`H\min(1,x/(T|j-x|))`$ 求和，碰到整数端点按 $`H`$ 计，区间外用绝对收敛及 $`\sum_j(\log j)j^{-1-1/\log x}\ll H^2`$。左边积分另用 $`\int_{-\tau}^{\tau}|\sigma+it|^{-1}dt\ll H`$。删二和高次幂只需 $`O(\sqrt x H^2)`$。全部误差均为 $`O(xR^{-9})`$。

在 $`[X^{1/4},3X]`$ 取 $`r_\chi(z)=-\sum z^{\rho-1}`$，和取刚才穿过的非例外零，计重数。每个下端 $`X^{1/4}`$ 的原函数值至多 $`2X^{1/4}`$，全族个数 $`O(T^{127})`$，总量仍为 $`O(YR^{-9})`$。为估计范数和，令 $`a_0=(\log X)/4`$，对每个零用 $`\exp(-a_0(1-\beta))`$。按层积分，总和至多常数乘

```math
 a_0\int_{c_7/(2\log T)}^\infty
 \exp(-(a_0-127\log T)u)\,du\ll e^{-cH/\log R},
```

超过一时用 $`N(0,T)`$ 即可。这样得到 (2)。没有把固定导子的素数定理误差直接乘上 $`R`$。

## 3. 双因子权和恢复相位

令 $`B_\chi=b_\chi+r_\chi`$。双因子阈值 $`w=\sqrt X e^{-d}`$，$`0\le d\le H/8`$，故 $`w>Y`$。记 $`E_{d,\chi}(u)=\sum_{j\le u}E_d(j)\chi(j)`$。对 $`w^2\le u\le3X`$ 有

```math
 E_{d,\chi}(u)=
 \sum_{w< p\le u/w}\chi(p)(P_\chi(u/p)-P_\chi(w))
 +\sum_{w< p\le\sqrt u}\chi(p)^2\log p .
```

非对角的两个次序正好给乘积的对数，平方补一次。用 (2) 代换内层，再交换积分，对外层 $`\chi(p)`$ 以 $`1/\log p`$ 分部求和。第一次代价 $`O(XR^{-9})`$，因区间素数倒数和有界。第二次代价至多常数乘

```math
 \int_w^{u/w}|B_\chi(v)|\frac{uR^{-9}}{v\log w}\,dv\ll XR^{-9}.
```

平方补项可吸收。以 $`z`$ 为两变量的乘积，前缀遂为下列密度的积分加 $`O(XR^{-9})`$，

```math
 L_{d,\chi}(z)=1_{z>w^2}\int_w^{z/w}
 B_\chi(p) B_\chi(z/p)\frac{dp}{p\log p}. \qquad (3)
```

其中 $`p`$ 是连续变量。只取 $`b_\chi`$ 的部分分别为 $`g_d(z),+g_d(z)z^{\beta_*-1},0`$，$`g_d`$ 同 [827](827-height-stepwidth.md)。余下密度一致为 $`O(\|r_\chi\|_\infty)`$，因为积分中两端均大于一。

在 $`a/q+\theta`$，$`|\theta|\le2R/X`$ 上，先将每个模 $`q`$ 特征换成诱导它的本原特征。奇素数中非单位总权 $`O(\log(2q))`$，双因子中没有非单位。对 $`P`$ 在 $`Y`$ 以下的前缀用 $`O(YH)`$ 即够。故每个扭曲和都可用相应密度在 $`[0,3X]`$ 上的正指数 Fourier 积分代替，分部求和后误差 $`O(XR^{-8})`$。

更具体地，记 $`G_{\bar\chi,q}(a)=\sum_{\ell\bmod q}^*\bar\chi(\ell)e(a\ell/q)`$，$`I(B)=\int_0^{3X}B(z)e(z\theta)\,dz`$。每个和的近似为

```math
 \sum_{\chi\bmod q}\frac{G_{\bar\chi,q}(a)}{\varphi(q)}I(B),\qquad
 B=B_{\chi^*}\ \text{或}\ L_{d,\chi^*}, \qquad (4)
```

其中 $`\chi^*`$ 为本原源。总逐点误差 $`O(XR^{-7})`$，含最初删去的非单位。弧总长 $`O(R^3/X)`$，任两未归一权的乘积积分只付 $`O(XR^{-4})`$，原和由模一前缀为 $`O(X)`$。

## 4. 同时扣掉的能量

设 $`R=\lfloor X^\eta\rfloor`$，用测度 $`d\nu=W\,d\xi/(3XH)`$。在 (4) 中只取模一和例外主部，双因子密度先以 $`\kappa_d`$ 代替 $`g_d`$，再除以 $`\kappa_d`$。于是得到 [836 第 2 节](836-height-stepshift.md) 的两式 $`x-y,x+y`$，仅分母范围和半宽改变。此处先限制 $`B_*+b\le B_*+1`$，所以除法常数只依赖 $`A`$。

对 (4) 中误差密度的 Fourier 积分 $`I_\chi`$，去掉有界的 $`W`$ 后可用精确正交

```math
 \sum_{a\bmod q}^*\left|\sum_{\chi\bmod q}
 \frac{G_{\bar\chi,q}(a)}{\varphi(q)} I_\chi\right|^2
 =\sum_{\chi\bmod q}\frac{|G_{\bar\chi,q}(1)|^2}{\varphi(q)}|I_\chi|^2 .
```

固定本原源后只对 $`q=fj,(j,f)=1`$ 且 $`j`$ 平方自由非零，系数是 $`f/\varphi(fj)`$，按 836 累加至多 $`S(R)=\log R+O(1)`$。由 Plancherel，(2)–(3) 的余项平方积分对本原源求和为 $`O_A(Xe^{-2cH/\log R})`$。按 833 第 2 节另付 $`O_A(X/H^2)`$ 代换两项 $`g_d`$。故各端在 $`\mathcal U_R`$ 上的 $`L^2(d\nu)`$ 误差为 $`O_A(\sqrt\eta e^{-c/\eta})+o(1)`$。

置 $`\delta=\int_{\mathcal U_R}(|x|^2+|y|^2)d\nu`$。照 836 的分母和及步平均估计，普通项给 $`\eta+o(1)`$，特征平方至多再给 $`\eta+o(1)`$。其交叉绝对积分为 $`O(\eta/\sqrt f)+o(1)=o(1)`$，因为若有例外，其导子趋于无穷。于是

```math
 \eta-o(1)\le\delta\le2\eta+o(1),\qquad
 \int_{\mathcal U_R}Z_i\overline{Z_j}\,d\nu
 =\delta+O_A(\eta e^{-c/\eta})+o(1) \qquad (5)
```

对 $`i,j>0`$ 和 $`i=j=0`$ 成立。两主部的范数都是 $`O(\sqrt\eta)`$，故误差由 Cauchy 得到。此处的 $`o(1)`$ 在固定 $`\eta`$ 后取极限。

## 5. 还原原来的弧外积分

按 [835 第 3–4 节](835-height-stepspan.md) 在 $`\mathcal U_R^c`$ 直接检验。由全圆公式和 (5)，用长度 $`t_i-\delta`$，素数端平方范数用 $`1-\delta`$，每个内积误差 $`O_A(\eta e^{-c/\eta})+o(1)`$。取 $`c'=1-\delta+\lambda\eta`$。由 836 第 3 节的展开，折线平方范数不超过

```math
 \begin{aligned}
 &\frac{A-\delta+c'}{2(A-\delta)}
 +\frac18\log\frac{B_*+b-\delta+c'}{A-\delta+c'}\\&=1-D\delta+\frac b{8(B_*+1)}+F\lambda\eta+O_A(\eta^2)
 \le1-D\eta/2+O_A(\eta^2)+o(1).
 \end{aligned}
```

先取 $`\eta`$ 充分小，再令 $`X`$ 充分大，此值小于一。折线的斜率差非负且总和 $`O_A(1)`$，835 的相位检验给每对的下界 $`c'-O_A(\eta e^{-c/\eta})-o(1)`$，不损失项数。扣除素数平方范数，余下至少 $`\lambda\eta-O_A(\eta e^{-c/\eta})-o(1)`$。再按集合包含关系回到 (1)。

**核验与边界。** 一般证明为纸面。Lean 辅助核验指数余量、乘积与临界参数分配。数值检查 297 组单位类能量和 2,121 组区间移动。结论只排除对混合乘积差整体取绝对值。下一步在 (4) 的两个因子相乘后，先按指定中心的相位合并同分母分子，检验有符号误差。
