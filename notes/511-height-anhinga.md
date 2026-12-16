# 511 · 在共同素端先相交，真实素数权只留越过截点的模数误差

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightAnhinga.lean)

[510](510-height-oilbird.md) 先按单表命中分类再求和。这里保留同一个素数 $`x`$，先把两次整除测试相乘。[224](224-smooth-blocks.md) 用过短 Möbius 和消去带大素因子的合数。本篇在同一端再扣小素数对数，恰好得到真实素数权。下述解析展开使用经典的除数配对。

取任意充分大偶数 $`n`$，$`H=\log n,h=1+\log H`$。令 $`v`$ 遍历 [484](484-height-lorikeet.md) 两表的所有中心和移位。固定充分大的常数 $`B`$，置

```math
 D=\sqrt n/H^B,\quad Y=n/D,\quad T=n/H^8,\quad I_v=(T,v-T].
```

以下 $`x,p`$ 是素数，$`d`$ 是正整数。对 $`(r,v)=1`$ 写

```math
 E_v(r)=\sum_{\substack{x\in I_v\\ x\equiv v\bmod r}}\log x-\frac{|I_v|}{\varphi(r)},\qquad
 U_v=\sum_{\substack{H^{30}< p\le Y,\ D/p< d\le D\\ (d,p)=1,\ (dp,v)=1}}
 \mu(d)\log p\,E_v(dp).
```

对每个这样的 $`v`$ 一致有

```math
 \boxed{\sum_{x+y=v,\ x,y\ {\rm prime}}\log x\log y
 =v\mathfrak S(v)-U_v+O(n/H^4).} \qquad (1)
```

因此以下是原题的纸面充分条件，仍待证。对每个充分大偶数，存在一个保留步长 $`s`$，使 $`m=n-s`$ 满足

```math
 \boxed{\Delta_n U-\Delta_m U
 \le s\left(\mathfrak S(n)-a_0(n)+1/2304\right)+o(s).} \qquad (2)
```

$`\Delta`$ 为各自的中心减幂移位平均，$`a_0`$ 是题面实际中心主弧除以 $`n`$。两表的 $`U`$ 共用 $`D,Y,T`$。只用分布定理处理了短模数，未把它外推至乘积 $`dp`$。

## 1. 乘积测试恰给素数权

取 $`x\in I_v,\ y=v-x`$。两端均大于 $`Y`$ 且不超过 $`n`$。有

```math
 M_D(y)=\sum_{d\mid y,\ d\le D}\mu(d),\qquad
 M_D(y)\left(\log y-\sum_{p\le Y}\sum_{k\ge1,\ p^k\mid y}\log p\right)
 = [y\ {\rm prime}]\log y .
```

若 $`y`$ 没有超过 $`Y`$ 的素因子，括号为零。否则写 $`y=Pr`$，$`P>Y`$ 为素数，$`r< D`$。短和恰好为 $`r`$ 的完整 Möbius 除数和，只在 $`r=1`$ 时为一。

固定 $`p\mid y`$。在 $`M_D(y)`$ 内，对 $`(p,d)=1`$ 的 $`d`$，只要 $`pd\le D`$ 就可和 $`pd`$ 配对消去，含平方的项本就为零。因此要扣的部分恰为

```math
 \sum_{p\le Y}\sum_{\substack{k\ge1\\p^k\mid y}}\log p
 \sum_{\substack{D/p< d\le D,\ d\mid y\\(d,p)=1}}\mu(d).
```

一次项用两条辅助表 $`v-2d,v-2p`$，在同一 $`x`$ 处读出右端能否分别被 $`d,p`$ 整除。两右端均为正，两个指示乘积为 $`[dp\mid v-x]`$。辅助表只传递整除信息，不要求满足 484 的选步规则。把共同指标放在同一位置，用整数映射 $`e_x\otimes e_{x'}\mapsto[x=x']e_x`$，然后按 $`x`$ 求和，符合[同点限制](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L135-L156)。实对数只在整计数读出后加权，亦可先保留 $`x`$ 再加权。不能把两个已经求过和的边际相乘。

## 2. 两个短和

对偶数 $`a\le 4n^2`$，$`n^{1/6}\le z\le n`$，任意固定 $`A>0`$，一致有

```math
 \sum_{d\le z,\ (d,a)=1}\frac{\mu(d)}{\varphi(d)}\ll_A H^{-A},
 \qquad
 \sum_{d\le z,\ (d,a)=1}\frac{\mu(d)\log d}{\varphi(d)}
 =-\mathfrak S(a)+O_A(H^{-A}). \qquad (3)
```

为核对变动的 $`a`$，在 $`\Re s>0`$ 分解

```math
 \sum_{(d,a)=1}\frac{\mu(d)d^{-s}}{\varphi(d)}
 =\frac{G_a(s)}{\zeta(1+s)},\qquad
 G_a(s)=\prod_p\frac{1-[p\nmid a]p^{-s}/(p-1)}{1-p^{-1-s}} .
```

$`G_a(0)=\mathfrak S(a)`$。令 $`\sigma=H^{-1/2}`$，系数为 $`g_a(b)`$。有 $`\sum_b|g_a(b)|b^\sigma\ll h^{O(1)}`$。在 $`p\nmid a`$ 处，非恒定项绝对和 $`O(p^{-2+\sigma})`$。在 $`p\mid a`$ 处，$`p\le H^2`$ 用 Mertens 乘积，余下至多 $`O(H)`$ 个，每个只多出 $`O(H^{-2+2\sigma})`$。

展开卷积，$`b>\sqrt z`$ 的尾即使多乘 $`O(H^2)`$ 也可略。余下用 [Mertens 函数界，定理 1.1 式 (9)](https://arxiv.org/pdf/2208.06141#page=2) 分部求和，$`\sum_{l\le z/b}\mu(l)/l`$ 和 $`\sum_{l\le z/b}\mu(l)\log l/l`$ 分别为零和负一加任意负次对数误差。极限由 $`1/\zeta(1+s)`$ 在零点的值与导数确定。这就给出 (3)。

## 3. 可直接去掉的三部分

以下乘 $`\log x`$ 在 $`I_v`$ 内求和。取 $`B`$ 足够大，使 [Bombieri–Vinogradov 定理 9.2.1](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12) 在模数 $`\le DH^{30}`$ 上、对端点和单位类取最大后，素数对数权误差绝对和 $`\ll nH^{-50}`$。若从素数幂出发，每模多付 $`O(\sqrt n H^2)`$，再加大 $`B`$。所有非单位类在这里都没有贡献，因为 $`x>T>Y`$，而模数每个素因子至多 $`Y`$。

* 对 $`M_D(y)\log y`$，分部求和至多多付 $`O(H)`$。主项为 $`\int_{I_v}\log(v-t)\,dt`$ 乘 (3) 的第一个和，故此部分为 $`O(n/H^5)`$。
* 在扣除项内，若 $`p^k\le H^{30}`$，对每个幂用一次上述定理，模数 $`dp^k`$ 在固定幂时互异。对应主项的除数和为 $`1/\varphi(p^k)`$ 乘 (3) 第一式在 $`a=vp`$ 上两截点之差，$`p\mid v`$ 时直接跳过。取 $`A=50`$，总计仍为 $`O(n/H^5)`$。
* 若 $`k\ge2,\ p^k>H^{30}`$，用 $`\tau`$ 表示除数个数。按 $`y`$ 计数，$`\sum_{y\le n,\ p^k\mid y}\tau(y)\ll (k+1)nH/p^k`$。两对数至多再乘 $`H^2`$。又 $`\sum_{k\ge2,p^k>H^{30}}(k+1)/p^k\ll H^{-10}`$，因抽出 $`(p^k)^{-1/3}`$ 后余和收敛。

## 4. 越界主项及方向

余下扣除项就是 $`U_v+|I_v|S`$，其中

```math
 S=\sum_{\substack{H^{30}< p\le Y,\ D/p< d\le D\\(d,p)=1,\ (dp,v)=1}}
 \frac{\mu(d)\log p}{\varphi(dp)} .
```

对 $`d>\sqrt D`$，固定 $`p`$，按 (3) 在 $`a=vp`$ 用第一式，乘 $`\log p/(p-1)`$ 求和后仍有任意对数节省。对 $`d\le\sqrt D`$，先固定 $`d`$，此时 $`p>D/d\ge\sqrt D`$。用素数定理带对数幂余项及分部求和，得

```math
 \sum_{\substack{D/d< p\le Y\\p\nmid dv}}\frac{\log p}{p-1}
 =\log(Y/D)+\log d+O_A(H^{-A}).
```

删去整除 $`dv`$ 的大素数只花 $`O(H/\sqrt D)`$。总误差可用 $`\sum_{d\le D}1/\varphi(d)\ll Hh`$。由 (3) 两式得到 $`S=-\mathfrak S(v)+O(H^{-6})`$。它在扣除项内，故恢复的是正主项。两端截尾至多损失 $`O(TH^2)`$，长度换成 $`v`$ 只损失 $`O(Th)`$，得到 (1)。

最后由 [485 第 1 节](485-height-bustard.md) 的两根筛和换权，$`C`$ 用 (1) 左边替换后误差 $`o(s)`$。具体在 $`I_v`$ 内换权每行花 $`O(Hh)`$，行数 $`O(nh/H^2)`$，外段用长度界。由 [491](491-height-pratincole.md) 的素因子对称差及 [492 第 3 节](492-height-shearwater.md) 的移位平均，两表的中心奇异级数之差、移位平均奇异级数之差均 $`O(H^{-1/3})`$。移位内 $`v`$ 可换为相应中心，且大表移位平均由 [004 第 1 节](004-truncation.md) 为 $`a_1(n)+o(1)`$。于是

```math
 C(n)-C(m)=s(\mathfrak S(n)-a_1(n))-(\Delta_n U-\Delta_m U)+o(s).
```

代入 (2) 即得 484 式 (3) 允许的精度。剩下要控制同一端点的相交误差。下一步先按 $`r=dp`$ 合并所有分解，检查有无符号抵消，再试换到互补因子 $`(v-x)/r`$，避免把每个分解分别计费。

Lean 核验短除数集及其 Möbius 和、配对、整数同余、局部因子和比较方向。整表解释、截尾、解析估计与充分性归约均为纸面证明。
