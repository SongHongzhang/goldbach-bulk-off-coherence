# 460 · 先取整直和，再从全局高度读出带符号差

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightJacana.lean)

[459](459-height-loon.md) 的单位加权只有在平方平均中才集中。这次把各嵌入放在不同块，先让范数平方相加。这样得到的高度仍按[同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L191-L239) 的定义取平均对数。

## 1. 构造

沿用 [457](457-height-skylark.md) 的四格 $`(a_h,v_j)`$ 和 [459](459-height-loon.md) 的 $`U,\eta,M,Q`$。令 $`E=1-\eta^M`$。令 $`\omega=\sqrt{-7}`$。取包含全部数据和全部 $`N`$ 次单位根的有限 Galois 扩张，群为 $`G`$。对 $`\nu^N=1`$，以 $`A=\nu\alpha`$ 代替 $`\alpha`$，取

```math
 r=A/\beta,\quad V=\frac{\omega}{A-\beta}=\sum_{l=0}^{N-1} A^l\beta^{N-1-l},
 \quad L(a)=A^a\beta^{1-a},\quad R(v)=A^v\beta^{C-1-v}.
```

列符号 $`s_j`$ 在前两格及填充格为一，后两格为负一。行因子 $`b_h`$ 在 $`x_i=1`$ 的第二、四格为一，其余为 $`E`$。构造整矩阵

```math
 T_\nu=UV\,\mathrm{diag}(b_h L(a_h))\,B\,
 \mathrm{diag}\left(\omega R(v_j)-4s_j R(v_j^0)\right),
 \qquad
 Y=\bigoplus_{\sigma\in G}\bigoplus_{\nu^N=1}\sigma T_\nu .
```

其中 $`v_j^0`$ 为 $`z=0`$ 的列指数。与四差相比，先把活动行的公共因子 $`A-\beta`$ 与 $`V^2`$ 合并为 $`\omega V`$，去掉 $`\omega`$ 和行符号，再按 [458](458-height-coot.md) 的办法补行。每一块的位移秩为一。直和在两端都用互不相交的子空间。

## 2. 相位求和

固定核所在的嵌入，在同一块族里让 $`\nu`$ 走遍所有选择。以下省略 $`\sigma`$，其中 $`\omega`$ 也取该嵌入的值。$`r^N=u=(-3+\omega)/4`$，用 [455](455-height-kinglet.md) 的正权

```math
 p_r=\frac{7/2}{N^2|1-r|^2},\qquad
 \sum_r p_r r^z=1-\frac{7|z|}{4N}+\frac{\omega z}{4N},
 \qquad |z|\le N.
```

定义 $`Z_j=z_i`$ 于该候选四格，填充处为零。于是

```math
 \sum_r p_r |\omega r^{s_j Z_j}-4s_j|^2=23+14 Z_j/N .
```

因为交叉项为 $`-8s_j\Re(\omega r^{s_j Z_j})`$。又 $`|V|^2=2^{1-1/N}N^2 p_r`$，故定义

```math
 P=2^{1+(C-1)/N}N^2 Q^2\sum_{\sigma\in G}|\sigma U|^2,\quad
 \rho_\sigma=\frac{|\sigma U|^2}{\sum_{\tau\in G}|\tau U|^2}.
```

任一嵌入仅置换直和的块。写 $`h_\infty`$ 为平均对数 Frobenius 范数，得到精确等式

```math
 \boxed{\frac{\exp(2h_\infty(Y))}{P}
  =\sum_{\sigma\in G}\rho_\sigma
   \sum_h |\sigma b_h|^2\sum_j
   \frac{|\sigma B_{hj}|^2}{Q^2}\left(23+\frac{14 Z_j}N\right).} \qquad (1)
```

同时遍历扭转和嵌入不需要假定两个数域线性无交。

## 3. 回到题面尺度

当 $`\sigma\eta=\eta^a`$ 时，$`|\sigma E|\le 2\pi |a|/Q`$。按 459 第 2 节的倒数平方和估计，$`\sum_\sigma \rho_\sigma|\sigma E|^2\ll Q^{-2}`$。故补行总代价为 $`O(1/Q)`$。每个活动行的前一列属于同一候选，列测试在 $`[9,37]`$ 内，用 459 式 (2) 得

```math
 \boxed{\frac{\exp(2h_\infty(Y))}{2P}
  =23d+\frac{14}N D+O(d/M^2+1/Q).} \qquad (2)
```

据 [454 式 (2)](454-height-siskin.md)，以下逐充分大偶数的下界足以推出原命题，仍未证明：

```math
 \frac{\exp(2h_\infty(Y))}{2P}
 \ge 23d+\frac{14}{H^2}(\Delta M_{\rm arc}-n/2304). \qquad (3)
```

## 4. 同一张量的有限处

在二进处 $`U,V,E`$ 都是单位。由于 $`|v_j-v_j^0|\le N`$，第二列项的赋值比第一项至少大一。按 457 的整共轭，每块指数逐组为 $`(c\pm z_i)/N,(c\pm(x_i+z_i))/N`$，其余为 $`c/N`$。令 $`S(x,z)`$ 为 $`Y`$ 的二进 Smith 指数平方和除以块数 $`N|G|`$。展开成对平方得

```math
 S(x,z)-S(x,0)-S(0,z)+S(0,0)=4D/N^2 .
```

指数平方和并非比较定理给出的局部值。下一步先用同一张量的行重排对照消去 (1) 的错配，再看相同输入下局部值和高度能否直接比较。单用 (2) 没有证明 (3)。

Lean 核验校准与共轭符号、归一化、填充尺度、二进赋值间隔、平方交叉项与有限和。直和、数域、局部整等价、范数及渐近归约为纸面结果。
