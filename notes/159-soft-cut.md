# 159 · 大导子也只取双对数高度

2026-12-14 · [题面](../README.md) · [Lean](../lean/SoftCut.lean)

[158](158-rad-lift.md) 用恰好一个导子的本原特征表示配对。若逐条特征估计截高误差，归一化后最多放大 $`v^2`$ 倍。下面先把一个近似误差移到整数层上。对同一范围的全部 $`r`$，无需 GRH，能将所需高度降到 $`Ch`$，其中 $`H=\log n,\ h=\log H`$，$`C`$ 为绝对常数。

## 1. 每一层实际放大多少

沿用 158 的 $`N=vr`$。若 $`(lm,N)=1`$，本原正交和仍在 $`v\nmid l+m`$ 时为零。在 $`l+m=kv`$ 时，乘以 $`\mu(r)/\varphi(v)`$ 后为

```math
 b_k=\sum_{e\mid(r,k)}\mu(e)\frac{\varphi(ve)}{\varphi(v)}
 =\prod_{p\mid(r,k)}(1-w_p),\qquad
 w_p=\begin{cases}p&p\mid v,\\ p-1&p\nmid v.\end{cases}
```

确实，158 的除数只能取 $`d=ve`$，而 $`r`$ 平方自由。故 $`b_1=1`$，$`|b_k|\le(r,k)\le k`$。非单位仍只贡献零。

## 2. 在竖带内加速衰减

恢复 [157](157-skew-pair.md) 的参数 $`m_0=\lceil100h\rceil`$，取原窗 $`p,q_B`$，$`B=9/4`$。记两者之一为 $`w`$，其 Mellin 变换为 $`W`$。固定 $`L`$ 足够大，令

```math
 \epsilon=H^{-L},\qquad
 M(s)=\exp\big(\epsilon(1-\cos(s/20))\big).
```

在 $`|\sigma|\le10`$ 上，$`\Re\cos((\sigma+\mathrm i t)/20)=\cos(\sigma/20)\cosh(t/20)\ge e^{|t|/20}/4`$。所以 $`|M|\le e^\epsilon`$，且对某个常数 $`C`$，

```math
 |M(\sigma+\mathrm i t)|\le e^{-H^2}\quad (|t|\ge Ch).\qquad (1)
```

先定好下文的 $`L`$，再取 $`C=20(L+4)`$ 即可。

定义 $`w_*`$ 为 $`WM`$ 在实部 2 上的 Mellin 反演。它为实值，且有

```math
 |w_*(x)-w(x)|\ll H^{-80}\min(x,x^{-10})\qquad(x>0).\qquad (2)
```

证明如下。$`W(M-1)`$ 在零处可去，故差的积分可移至 $`\sigma=-1,10`$。在这两条线上，157 第 3 节的逐次积分在 $`|t|\ge10`$ 仍成立，分母 $`|s+j|\ge|t|`$。取固定 $`C_0`$ 足够大，在 $`|t|\ge C_0 h`$ 有 $`|W|\ll (1+|t|)^{-2}4^{-m_0}`$。有界高度直接用期望式。两条线上 $`W`$ 的绝对值积分均一致有界。在 $`|t|\le C_0h`$ 用 $`L>C_0/20+100`$，则 $`|M-1|\ll H^{-100}`$。故两条线的差积分都达到 (2) 的要求。由同样移线和 Fourier 反演，$`w_*`$ 的 Mellin 变换在 $`0<\Re s<10`$ 确为 $`WM`$。

## 3. 两次替换的顺序

仍取 158 的 $`A=v^{1/100}`$ 和 $`\mathcal D,D(s)`$。记 $`f_*,g_*`$ 为两条新窗施加 $`\mathcal D`$ 后的结果。比较时旧窗 $`f,g`$ 也用本篇的 $`m_0`$，所以原先的整数层论证不变。

先比较算术配对。所有窗一致有界。由 (2)，两种窗在任何点的差都为 $`O(H^{-80})`$，在 $`x\ge2`$ 时为 $`O(H^{-80}x^{-10})`$，因为伸缩只增大自变量。对 $`k\ge4`$，至少一端 $`x=l/v`$ 或 $`y=m/v`$ 不小于 $`k/2`$，旧窗在该端为零。故两种交叉核的差对所有 $`k\ge1`$ 均为 $`O(H^{-80}k^{-10})`$，前三层放宽常数。使用第 1 节，换窗总误差至多

```math
 \ll H^{-80}\sum_{k\ge1} k\cdot k^{-10}\cdot k(H+\log k)^2
 \ll H^{-78}.
```

这里一个 $`k`$ 来自正交系数，另一个来自配对数除以 $`v`$。158 的端点误差 $`O(v^{-1/100}H^2)`$ 更小。

再比较零点和。用 158 的 $`F,G`$，但均匀变量参数换成 $`m_0`$。设

```math
 U_\chi=\sum_{|\Im\rho|\le Ch}v^{\rho-1/2}F(\rho)M(\rho),\qquad
 V_\chi=\sum_{|\Im\rho|\le Ch}v^{\rho-1/2}G(\rho)M(\rho).
```

沿用 158 第 3 节的移线。乘上 $`M`$ 不影响负整数和零处的消去。左线界仍为 $`O(v^{-5} A^{27}H^2)`$，因 $`M`$ 在整条竖带有界。由 (1)，横边、右线尾和删掉的零点现在都带 $`e^{-H^2}`$，其余因子只损失 $`v`$ 的固定次幂。故单条特征仍只有 $`O(v^{-4})`$ 的误差。$`S_\chi(f_*),S_\chi(g_*)\ll\sqrt v H`$ 可直接用 (2) 和无穷尾的十次衰减。把这一次误差逐条相加已足够。于是

```math
 \boxed{\displaystyle
 \frac{R_w(v)}n=\frac{\mu(r)}{2\varphi(v)}
 \sum_{\chi\bmod vr}^{*}\chi(-1)
  \left(|U_\chi+V_\chi|^2-|U_\chi-V_\chi|^2\right)
 +O(H^{-78}).}
```

这次换窗依赖于先控制整族在各层的总贡献。公式未给出截高内的奇偶抵消估计。由 [139](139-local-root.md) 回到原题时仍须处理主弧、正修正和逐偶数的符号，原题未证。

[SoftCut.lean](../lean/SoftCut.lean) 按 [009](009-marks.md) 环境严格通过，仅用标准三公理。BOC.SoftCut.realCos、strip、taper、far 核验竖带乘子的衰减，weight、leakage、transfer 核验乘积、端点和换窗误差代数。Mellin 反演、特征和及误差求和均属纸面。
