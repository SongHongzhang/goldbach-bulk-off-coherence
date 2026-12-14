# 082 · 指定相位的二阶矩检验

2026-12-14 · [题面](../README.md) · [Lean](../lean/CosMoment.lean)

[080](080-short-relation.md) 的频差界带有维数和精度的损失。改用紧支撑自相关，逼近失败时函数值和二阶导数同时消失。这样能保留指定相位，并给出与维数无关的频差上界。

## 1. 结论

给定实向量 $`\lambda,\theta\in\mathbb R^d`$，$`d\ge1`$，窗口半径 $`R>0`$，精度 $`0<\eta_j<\pi`$，以及非负数 $`w_j`$ 总和为一。若不存在 $`|v|<R`$ 使每个 $`v\lambda_j-\theta_j`$ 距离 $`2\pi\mathbb Z`$ 严格小于 $`\eta_j`$，则有整数向量 $`m`$ 满足

```math
 \cos(m\cdot\theta)<-1/4,\qquad
 R^2(m\cdot\lambda)^2+\sum_j w_j\eta_j^2m_j^2<8\pi^2.
 \qquad (1)
```

取 [081](081-linear-phase.md) 的高度差向量、线性目标、半径 $`L/2`$、精度 $`1/h`$ 和等权，就能把该篇的第二种可能收紧为

```math
 \|m\|_2<\sqrt8\pi h\sqrt d,\qquad
 \frac{\arccos(-1/4)}{H+a}<|m\cdot\lambda|<
 \frac{2\sqrt8\pi}{L}.
```

## 2. 自相关

令 $`f_s(x)`$ 在 $`|x|\le s/2`$ 上等于 $`\cos(\pi x/s)`$，其余处为零。卷积 $`B_s=f_s*f_s`$ 在 $`|x|\le s`$ 上等于

```math
 \frac{s-|x|}{2}\cos(\pi |x|/s)
 +\frac{s}{2\pi}\sin(\pi |x|/s),
```

在其余处为零。直接微分可见它二次连续可微，在零集上前两阶导数均为零，且

```math
 B_s''+(\pi/s)^2 B_s
 =(\pi/s)\sin(\pi |x|/s)\quad (|x|\le s).
```

右侧非负。将 $`B_{\eta_j}`$ 按周期 $`2\pi`$ 求和得 $`F_j`$。其 Fourier 系数为 $`|\widehat f_{\eta_j}(l)|^2/(2\pi)`$，这里实线变换使用 $`e^{-ilx}`$。分部积分两次（保留一阶导数的端点项）给出系数 $`O_{\eta_j}((1+|l|)^{-4})`$，故二阶导数级数也绝对收敛。

## 3. 用失败条件重新分配权重

定义非负函数

```math
 P(y)=\int_{\mathbb R}B_R(v)\prod_j F_j(v\lambda_j-y_j)\,dv
 =\sum_m a_m\cos(m\cdot y),\qquad
 a_m=|\widehat f_R(m\cdot\lambda)|^2\prod_j\widehat F_j(m_j).
```

这里周期系数用归一化积分。所有系数非负且 $`a_0>0`$。按 $`a_m/P(0)`$ 取期望，记 $`c=\cos(m\cdot\theta)`$，$`q`$ 为 (1) 第二式左侧除以 $`\pi^2`$。

每次把一个 $`F_j`$ 换为 $`-F_j''`$，级数中就多乘 $`m_j^2`$。把 $`B_R`$ 换为 $`-B_R''`$ 则多乘 $`(m\cdot\lambda)^2`$。在零向量处用第 2 节的微分不等式，得到 $`\mathbb E q\le 1+\sum_j w_j=2`$。

逼近失败时，在 $`y=\theta`$ 处对每个 $`v`$ 都至少有一个因子为零。换入任一负二阶导数后乘积依旧为零。因此

```math
 \mathbb E c=\mathbb E(qc)=0,\qquad
 \mathbb E c^2=(1+P(2\theta)/P(0))/2\ge1/2.
```

用 $`1-c`$ 乘原概率，仍为概率。新分布下 $`c`$ 的均值至多为 $`-1/2`$，$`q`$ 的均值仍至多为 2。于是 $`9c+9/4+q`$ 的均值严格为负。取负值的一项，由 $`q\ge0`$ 和 $`c\ge-1`$ 得 (1)。

## 4. 核验范围

Lean 4.36.0 严格通过，仅标准三公理。

| 定理 | 内容 |
| --- | --- |
| BOC.CosMoment.extract | 在可求和概率权下，由两个均值界提取同时满足两个严格不等式的指标 |

自相关、换权和应用为纸面推导。频差区间仍非空，尚未排除真实零点表落入该区间。
