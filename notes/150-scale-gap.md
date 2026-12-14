# 150 · 用空配对区间消去相近高度的零点对

2026-12-14 · [题面](../README.md) · [Lean](../lean/ScaleGap.lean) · [短零点表](091-wide-spectrum.md) · [截平修正](139-local-root.md)

假设 Dirichlet GRH。每个和数 $`v=n,n\pm2^j`$ 单独取模 $`v`$，各自处理全部 Dirichlet 特征。将素数权的范围连续减半，第一次减半后所有真实配对都恰好消失。这给出一批可自由叠加的恒等式。下面选择系数，扣去有限主弧和，同时删去一条特征内高度相同或接近的零点对。

## 1. 只保留哪些零点对

沿用 [144](144-triangle-mask.md) 的 $`H=\log n,h=\log H,T(v),A,\tau`$，给所有 $`v`$ 使用同一个 $`n`$ 的参数。令

```math
 \delta=H^{-5},\qquad Y=H^6,\qquad m=\lceil24h\rceil,\qquad
 t_v=T(v)\varphi(v)/v .
```

取光滑实函数 $`0\le w\le1`$，支撑在 $`[\delta,1-\delta]`$，在 $`[2\delta,1-2\delta]`$ 等于 1，两端单调且 $`w^{(k)}\ll_k\delta^{-k}`$，例如缩放一个固定平滑阶跃。定义

```math
 W(s)=\int_0^1 w(x)x^{s-1}\,dx,\qquad
 P_v(X)=(1-X)^m(1+(2^{m+1}t_v-2)X).
```

此处 $`P_v`$ 表示多项式。对模 $`v`$ 的特征 $`\chi`$，令 $`d_\chi`$ 为导子，取诱导它的本原特征的非平凡零点 $`1/2+\mathrm i\gamma`$，按重数计。写

```math
 b_\gamma=v^{\mathrm i\gamma}W(1/2+\mathrm i\gamma),\qquad
 X_{\gamma,\eta}=\exp(-\mathrm i(\gamma-\eta)\log 2).
```

定义实数

```math
 Z(v)=\frac1{\varphi(v)}
 \sum_{\substack{\chi\bmod v\\d_\chi\ge v\exp(-60h^2)}}\chi(-1)
 \Re\!\!\sum_{\substack{|\gamma|,|\eta|\le Y\\ |1-X_{\gamma,\eta}| >1/4}}
 b_\gamma\overline{b_\eta}\,P_v(X_{\gamma,\eta}).
```

两个零点来自同一条特征。凡 $`|\gamma-\eta|\le1/3`$ 的项都已排除，实际上排除了差值模 $`2\pi/\log 2`$ 接近零的所有项。本文的纸面结论是

```math
 \boxed{\displaystyle R_w(v)/n-T(v)=Z(v)+O(h/H^5).}\qquad (1)
```

这里 $`R_w`$ 仍是原题的截断素数对数权配对，光滑窗仅用于推导。由 [139](139-local-root.md) 和 144，

```math
 \frac{J(n)}n=(1-\tau)Z(n)-AZ+
 \tau(2-T_0(Q)-T_0(Q/2))+O(h/H^5).
```

正修正的量级为 $`H^{-4}`$。所以只需证明 $`(1-\tau)Z(n)-AZ\ge-1/1152`$。这一带符号比较仍未证明。

## 2. 模数取成和数

令 $`x_j=v/2^j`$，$`0\le j\le m+1`$，于是 $`x_j\gg v/H^{17}`$。设

```math
 S_j(\chi)=\frac1{\sqrt{x_j}}\sum_{l\ge1}\Lambda(l)\chi(l)w(l/x_j),\qquad
 C_j=\frac1{\varphi(v)}\sum_{\chi\bmod v}\chi(-1)|S_j(\chi)|^2 .
```

正交性要求两端与 $`v`$ 互素且和为 $`v`$ 的倍数。两端严格介于 0 与 $`x_j`$ 之间，故 $`C_j=0`$ 对每个 $`j\ge1`$ 精确成立，$`C_0`$ 则只取和为 $`v`$ 的一层。于是

```math
 C_0=R_w(v)/n+O(h/H^5).\qquad (2)
```

核对端点。任何一端为高次素数幂时，只有 $`O(\sqrt v H)`$ 种选择，每个至多一个伙伴。非单位的素数对只能为两个 $`v/2`$。将素数范围限回题面的 $`P_n`$、将分母改为 $`n`$，连同上述损失总共至多 $`O(H^3/\sqrt n)`$。余下只须去掉两端各长 $`2\delta v`$ 的过渡区。对其中一个区间按 [003 第 2 节](003-energy.md) 用大筛，取区间长度 $`M=\lceil2\delta v\rceil`$，筛到 $`M^{1/16}`$，分母至 $`\sqrt M`$。平移区间不改频率间距及平方模，仍禁止模素数的 0 和 $`v`$ 两类，重合处只算一类。因 $`\log M\sim H`$，所得计数至多 $`O(Mh/H^2)`$。这证明 (2)。

## 3. 在同一张零点表上改变尺度

对每个 $`j`$ 和特征一致有

```math
 S_j(\chi)=\mathbf1_{d_\chi=1}\sqrt{x_j} W(1)
 -\sum_{|\gamma|\le Y} b_\gamma \exp(-\mathrm i j\gamma\log2)
 +O(H^{-90}).\qquad (3)
```

这里导子可以大至 $`v`$。以下核对与 [095 第 2 节](095-half-arc.md) 的范围差异。换成本原特征只需补 $`p\mid v`$ 上的素数幂，损失 $`O(H^2/\sqrt{x_j})`$。在实部 $`1+1/H`$ 用 Mellin 反演，将 $`-(L'/L)(s,\chi^*)x_j^{s-1/2}W(s)`$ 的积分移到实部 $`1/10`$。在所用竖带内

```math
 |W(\sigma+\mathrm it)|\ll (1+|t|)^{-1},
 \qquad |W(\sigma+\mathrm it)|\ll_k H^{5k}(1+|t|)^{-k}.
```

第一界用有界变差，第二界反复分部积分。[058](058-density-fourier.md) 和 [091 第 2 节](091-wide-spectrum.md) 的圆盘估计在 $`d_\chi\le v`$、$`|t|\le n^4+4`$ 仍给出 $`O(H)`$ 的局部零点数和对数导数展开余项。确实，最外半径 1.99 的圆盘内实部至少 0.01，非主特征前缀和至多为导子，分部求和后函数模的对数上界仍为 $`O(H)`$。主特征先消去极点。

由 GRH，实部 $`1/10`$ 上对数导数为 $`O(H)`$。横边在正负高度绝对值 $`[n^4,n^4+1]`$ 中避开零点纵坐标的 $`H^{-2}`$ 邻域，对数导数为 $`O(H^3)`$。左边积分为 $`O(x_j^{-2/5}H^2)`$，横边和原线尾部由第二界任意省幂。取极点和零点留数后，删去 $`Y`$ 以上的零点代价至多为

```math
 \ll_k H^{5k+1}Y^{1-k}=H^{7-k}.
```

取 $`k=110`$ 即得 (3)。由第一界及单位高度计数，截高内 $`\sum|b_\gamma|\ll Hh\ll H^2`$。

## 4. 两个指定值与一段小值

写 $`P_v(X)=\sum_j c_j X^j`$。由 [001](001-multiples-of-six.md) 的有限和取绝对值，

```math
 |T(v)|\le
 \prod_{p\mid v}\left(1+\frac1{p-1}\right)
 \prod_{p\nmid v}\left(1+\frac1{(p-1)^2}\right)\ll v/\varphi(v).
```

故 $`t_v=O(1)`$，$`\sum|c_j|\ll4^m\ll H^{34}`$。有

```math
 P_v(0)=1,\qquad P_v(1/2)=t_v,\qquad
 |P_v(X)|\ll2^{-m}\quad (|X|=1,\ |1-X|\le1/4).
```

将 (3) 代入 $`\sum_j c_j C_j=C_0`$，主特征的极点平方恰好给出

```math
 \frac{v}{\varphi(v)}W(1)^2 P_v(1/2)
 =T(v)W(1)^2=T(v)+O(h/H^5).
```

最后用了 $`v/\varphi(v)\ll h`$。极点与其余项的交叉总贡献至多 $`O(H^{36}\sqrt v/\varphi(v))`$，因仅一条特征有极点。代入误差的其余项总共至多 $`O(H^{34+2-90})`$。零点平方展开后每一对恰带乘子 $`P_v(X_{\gamma,\eta})`$。在所述小值区间，全部贡献的绝对值至多 $`O(H^4 2^{-m})=O(H^{-12})`$。重零也包括在内。

最后去掉小导子。导子为 $`d\mid v`$ 的特征至多 $`d`$ 条，故被删比例至多

```math
 \frac v{\varphi(v)}\sum_{\substack{l\mid v\\l>\exp(60h^2)}}\frac1l
 \le\frac v{\varphi(v)}H^{-60}
       \prod_{p\mid v}(1-p^{-1+1/h})^{-1}
 \ll h^2 H^{-60}.
```

为看末步，把素因子依次换成同样多个最小素数，乘积只增。替换后最大素数为 $`O(H)`$，因为这些素数的连乘积不超过 $`v`$，用素数定理即可。此时 $`p^{1/h}-1\ll(\log p)/h`$，与通常 Mertens 乘积的对数之差有界。每条特征的代价至多 $`O(H^{34+4})`$，故删除损失远小于 (2) 的误差。合并即得 (1)。

## 5. 适用范围

这里只在每个模数内部调整素数和的范围。与 [098](098-dilation-frame.md) 对许多素模数的 Jacobi 双特征平均不同，这里每一项使用同一特征的两个零点。多项式在保留区域可能很大，删去近对角线还没有控制余下项的符号。下一步检验能否扩大删除区域并限制系数的增长。

[ScaleGap.lean](../lean/ScaleGap.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.ScaleGap.zero、center、near 核验多项式的两个指定值与小值界，empty、select 核验正交后可保留的和数，combine、pair 核验有限加权求和与平方展开。Dirichlet GRH 的使用、显式公式、筛和最终渐近式都属于纸面证明。
