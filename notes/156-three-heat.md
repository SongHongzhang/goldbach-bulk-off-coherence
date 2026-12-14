# 156 · 用三个指数窗抵消同高零点

2026-12-14 · [题面](../README.md) · [Lean](../lean/ThreeHeat.lean)

[077](077-parity-laplace.md) 在小模数零余类上得到过奇偶特征的平方差。这里取和数本身为模数，并同时处理三个尺度。假设 Dirichlet GRH，以下是纸面推导。

## 1. 三个约束

沿用 [150](150-scale-gap.md) 的记号。令 $`H=\log n,\ h=\log H,\ v=n,n\pm2^j`$，所有移位共用 [144](144-triangle-mask.md) 的有限主弧和 $`T(v)`$，写 $`t_v=T(v)\varphi(v)/v=O(1)`$。任取 $`12h\le a\le 16h`$，置

```math
 x=e^{-a},\qquad u=t_v a^2,\qquad
 c_1=\frac{1-u(12x^2-18x^3)}{x(1-8x+9x^2)},\quad
 c_2=12u-8c_1,\quad c_3=9c_1-18u .
```

以 $`W(r)=\sum_{j=1}^3 c_j e^{-jar}`$ 为窗。直接计算得

```math
 W(1)=1,\qquad \sum_j\frac{c_j}{ja}=0,\qquad
 \sum_j\frac{c_j}{(ja)^2}=t_v .
```

三个条件依次保留目标层、消去同高、匹配极点。每个 $`c_j=O(1/x)`$。对整数 $`k\ge2`$，有 $`W(k)=x^{k-1}(1+O(x))`$，故充分大时余层都非负。

## 2. 从配对到平方

设 $`S_\chi(b)=v^{-1/2}\sum_{l\ge1}\Lambda(l)\chi(l)e^{-bl/v}`$。对每个正整数 $`k`$，记

```math
 B_k(v)=\frac1v\sum_{\substack{l,m\ge1,\ l+m=kv\\ (lm,v)=1}}
                   \Lambda(l)\Lambda(m).
```

正交性给出

```math
 \frac1{\varphi(v)}\sum_{\chi\bmod v}\chi(-1)
     \sum_j c_j |S_\chi(ja)|^2
 =B_1(v)+\sum_{k\ge2}W(k)B_k(v).
```

右端尾和在 $`[0,O(H^2x)]`$ 内，因为 $`B_k\ll k(H+\log k)^2`$。由 [153 第 1 节](153-thin-gap.md) 的素数幂、互素及端点检查，$`B_1=R_w(v)/n+O(H^3/\sqrt n)`$。指数窗在向零的一端无需截断。

令 $`d_\chi`$ 为导子，在对应本原特征的非平凡零点 $`\rho=1/2+\mathrm i\gamma`$ 上按重数求和。对 $`b=a,2a,3a`$ 一致有

```math
 S_\chi(b)=\mathbf1_{d_\chi=1}\frac{\sqrt v}b
 -\frac1{\sqrt b}\sum_{|\gamma|\le 100h}
       \Gamma(\rho)(v/b)^{\mathrm i\gamma}+O(H^{-90}).
```

确实，换回本原特征至多花 $`O(H^2/\sqrt v)`$，对每个 $`p\mid v`$ 将幂分至 $`p^r\le v`$ 和其后指数衰减的部分即可。在 150 第 3 节的移线中用 $`\Gamma(s)(v/b)^s/\sqrt v`$。实部 $`1/10`$ 的积分为 $`O(v^{-2/5}H)`$，横边和原线尾由 Gamma 的指数衰减消去。线内只有极点和非平凡零点。由 $`|\Gamma(1/2+\mathrm i t)|^2=\pi/\cosh(\pi t)`$ 及每单位高度 $`O(H+\log(2+|t|))`$ 个零点，绝对权和为 $`O(H)`$，截去的尾部为 $`O(H^{-100})`$。

## 3. 只留大导子

取 $`D=100h^2/\log h`$。定义

```math
 E_v(b)=\frac1{\varphi(v)}
 \sum_{\substack{\chi\bmod v\\ d_\chi\ge v e^{-D}}}\chi(-1)
 \left|\sum_{|\gamma|\le100h}\Gamma(\rho)(v/b)^{\mathrm i\gamma}\right|^2,
 \qquad Z_a(v)=\sum_{j=1}^3\frac{c_j}{ja} E_v(ja).
```

删去的小导子所占比例至多

```math
 \frac v{\varphi(v)}e^{-\alpha D}
       \prod_{p\mid v}(1-p^{-1+\alpha})^{-1}
 \le H^{-50+o(1)},\qquad \alpha=\frac{\log h}{2h}.
```

第一步按 150 第 4 节，第二步把素因子换成同样多个最小素数，最大为 $`O(H)`$。因 $`p^\alpha\ll\sqrt h`$，乘积的对数为 $`O(\sqrt h\log h)=o(h)`$。每条零点平方乘系数至多 $`O(H^{18})`$，所以删项损失为 $`O(H^{-30})`$。

极点平方贡献恰为 $`T(v)`$。极点的交叉项只来自一条特征，贡献 $`O(H^{17}\sqrt v/\varphi(v))`$。展开三个零点平方，任意相同高度的两项都乘 $`\sum_j c_j/(ja)=0`$，包括同一个重零的不同副本。于是

```math
 -O(H^{-30})\le Z_a(v)-\big(R_w(v)/n-T(v)\big)
 \le O(H^2 e^{-a}+H^{-30}).
```

## 4. 两个方向

对各个 $`v`$ 可以独立选尺度，记 $`Z(v)=Z_{a_v}(v)`$。按 [139](139-local-root.md) 定义 $`P=\tau(2-T_0(Q)-T_0(Q/2))\asymp H^{-4}`$，令 $`Y=(1-\tau)Z(n)-AZ`$。有

```math
 J(n)/n=Y+P+O(H^{-6}).
```

所以对每个充分大偶数找到一组选取使 $`Y\ge-1/1152`$ 就足够。反过来，冻结下界成立则对所有选取均有 $`Y\ge-1/1152-P-O(H^{-6})`$。只靠调节这三个尺度，$`Y`$ 的变化至多 $`O(H^{-10})`$。尚缺一侧比较，且三个系数可大至 $`H^{16}`$。下一步要在保留同高消去时去掉这项放大。

[ThreeHeat.lean](../lean/ThreeHeat.lean) 在 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.ThreeHeat.positive、layer、diagonal、pole、two 核验分母、三项约束及多项式界，repeated 核验按高度删项，reverse 核验反向误差。显式公式、导子计数及渐近估计均为纸面。原题未证。
