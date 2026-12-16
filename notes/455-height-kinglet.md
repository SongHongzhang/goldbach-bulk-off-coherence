# 455 · 共轭相位的正权平均同时恢复带符号和与绝对值和

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightKinglet.lean)

[454 式 (1)](454-height-siskin.md) 用一个复嵌入和一个二进局部值逼近 $`D`$。现在固定同样大小的矩阵，允许取一族共轭相位。所得有限恒等式不需要筛法，也对任意 $`x_i\in\{0,1\},z_i\in[-N,N]\cap\mathbb Z`$ 成立。

## 1. 先看能否消去中心

写 $`\omega=\sqrt{-7}`$，取正虚部，$`u=(-3+\omega)/4`$，即前篇的 $`\pi/\bar\pi`$。取 $`r^N=u`$。所有这种根都是 $`\alpha/\beta`$ 在固定 $`\omega`$ 的嵌入下的可能值。确实，$`u`$ 在 $`\pi`$ 处的赋值为一，由 Eisenstein 判别法 $`X^N-u`$ 在 $`\mathbb Q(\omega)`$ 上不可约，再延拓嵌入即可。

单个根在 $`z=N`$ 时的虚部永远是 $`\Im u\ne0`$。若用相邻两个根取差，则在该处恰为零。例如 $`r_0=\exp(\mathrm i\theta/N),r_1=r_0\exp(2\pi_{\rm circ}\mathrm i/N)`$，则

```math
 G(y)=\frac{\sin((\theta+2\pi_{\rm circ})y)-\sin(\theta y)}{2\pi_{\rm circ}}
```

满足 $`G(1)=G(0)=0,G'(0)=1`$。照 454 第 4 节，在真实输入上有 $`N\sum_{i\in S}G(z_i/N)=-\sum_{i\in S} k_i+o(n/H)`$。中心命中时用 $`G(1)=0`$，误差仍由 $`\sum c_i k_i`$ 支付。

## 2. 一张矩阵及参照

从 454 的 $`T_+`$ 取第一位置的归一化对角项，再取左输入全为零、右输入不变的参照矩阵。取同一个嵌入，相减得到

```math
 W(r)=\frac{\sum_i(r^{x_i+z_i}-r^{z_i})}{r-1}
     =\sum_{i\in S} r^{z_i}.
```

这里 $`S`$ 表示左位为一的集合。用下列严格正的权重

```math
 p_r=\frac1{N^2}\left|\sum_{j=0}^{N-1} r^j\right|^2
     =\frac{|1-u|^2}{N^2 |1-r|^2}.
```

对所有 $`N`$ 个根展开平方求和，由正交性只有相同下标存活，所以 $`\sum_r p_r=1`$。记 $`F(l)=\sum_r p_r r^l`$。因

```math
 p_r(r-1)^2=-|1-u|^2 r/N^2 ,
```

对 $`0\le l\le N-2`$ 得 $`F(l+2)-2F(l+1)+F(l)=0`$。端点 $`F(0)=1,F(N)=u`$，故 $`F(l)=1+(u-1)l/N`$ 对 $`0\le l\le N`$ 成立，负数用共轭。

## 3. 精确的两个坐标

令 $`T=\sum_{i\in S}|z_i|`$，$`D=\sum_{i\in S}z_i`$。将上式求和得

```math
 \boxed{Y=\sum_r p_r W(r)=d-\frac{7T}{4N}+\frac{\omega D}{4N}.} \qquad (1)
```

若写 $`P_+=\sum_i x_i(z_i)_+,P_-=\sum_i x_i(-z_i)_+`$，则

```math
 P_\pm=N\left(\frac{2(d-\Re Y)}7\ \pm\ \frac{2\Im Y}{\sqrt7}\right).
```

这里一般有 $`P_+\ne N\sum c_i x_i`$，因为中心和移位可能同中。两项同时少掉 $`\sum_i x_i c_i k_i`$，相减恰消去。由 [450](450-height-dipper.md)，下式对每个充分大偶数成立就足够，仍未证明。

```math
 \boxed{\Im Y\ge\frac{\sqrt7}{4H^2}(\Delta M_{\rm arc}-n/2304).} \qquad (2)
```

## 4. 整性与方向

令 $`Z=4N(Y-d)/\omega=D+\omega T`$。在 $`\omega`$ 上方的素位，归一化 $`v(\omega)=1`$。对有理整数 $`a`$ 有 $`v(a)=2v_7(a)`$。两项的有限赋值奇偶性相反，因此

```math
 v(Z)=\min(2v_7(D),1+2v_7(T)),\qquad Z\bar Z=D^2+7T^2
```

并约定零的赋值为无穷。两项数据在全部 $`z_i`$ 取反时不变，而 $`D`$ 反号。即使只取 $`c_i=1,k_i=0`$ 和 $`c_i=0,k_i=N`$ 各一张单行表也如此。这只限制任意输入上的推断。相反，给定实数 $`b`$ 及 $`t>0`$，

```math
 |Z-b+t|^2-|Z-b-t|^2=4t(D-b).
```

这两个有向平移可见方向，比较它们的大小仍需输入。下一步直接研究向量 $`(r^{z_i}-1)_r`$ 在上述正权下的内积。先核同号时相交长度和异号跨端点时的修正，再把整个平方和同移位的高次计数比较。

Lean 核验二阶差分、仿射插值、正负拆分和有向平方差等有限步骤。共轭选择、权重归一、素位和到题面的归约为纸面推导。
