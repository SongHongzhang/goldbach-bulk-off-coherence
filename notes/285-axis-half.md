# 285 · 把移位放进半圆上的正核

2026-12-16 · [题面](../README.md) · [Lean](../lean/AxisHalf.lean)

[284](284-axis-odd.md) 先截取配对误差，再估计很多素频的共同平均。现在把移位放在内层，直接作用于原题的单端素数和。只需一条共用随机平移的平方轨道，长度可取 $`\lceil(\log\log n)^4\rceil`$。本篇不使用 GRH。

## 1. 半圆因子分解

取 $`C(x)=\max(\cos(2\pi x),0)`$。对任意实数 $`v`$，

```math
 2\pi\int_{1/4}^{3/4} C(x-v)\,dx=1-\cos(2\pi v). \qquad (1)
```

由周期性及反射，只需算 $`0\le t=2\pi v\le\pi`$。角度变量的积分从 $`\pi/2-t`$ 到 $`3\pi/2-t`$。在 $`\pi/2`$ 处切开，后段为零，前段为 $`1-\sin(\pi/2-t)`$。

沿用题面 $`S_n,\mathfrak m_n,L=L_n`$。写 $`e(u)=\exp(2\pi i u)`$，

```math
 Z(t)=e(-nt/2)S_n(t),\qquad
 G(x)=\frac{\pi}{nL}\sum_{j=1}^L\int_{\mathfrak m_n}
 C(x-2^jt)\big((\Re Z(t))^2-(\Im Z(t))^2\big)\,dt .
```

每个实平方和虚平方前的核都非负。令 $`g(u)=G(1/4+u/2)`$，先在 $`[0,1]`$ 定义再周期延拓。由反射 $`t\mapsto1-t`$ 知 $`G`$ 偶，故 $`g(0)=g(1)`$。由 (1) 和 [001 第 1 节](001-multiples-of-six.md) 的截平误差，

```math
 \mu=\int_0^1g(u)\,du
 =\frac1n\Re\int_{\mathfrak m_n}(1-K_n(t))Z(t)^2\,dt
 =J(n)/n+O(1/H),\qquad H=\log n. \qquad (2)
```

## 2. 平方可积的导数

令 $`h=\log H`$。对每个整数 $`r`$ 一致有

```math
 \left|\int_{\mathfrak m_n}Z(t)^2e(rt)\,dt\right|\ll nh.
```

全圆项为和数 $`n-r`$ 的配对权，只可能在 $`1\le n-r\le 2n`$ 时非零。[003 第 2 节](003-energy.md) 写的是中心附近，证明逐字适用到这个区间。第一坐标仍落在长度 $`n`$ 的区间，两个禁止类仍为 0 和和数，末步只用正和数不超过 $`2n`$ 时的欧拉乘积界。主弧项直接用同篇第 3 节的平方积分。取实部后可用正负两个频率的界。

分段积分两次得 $`|\widehat C(k)|\ll(1+|k|)^{-2}`$，第一次没有跳跃，第二次只需计两个端点及有界的分段二阶导数。因此

```math
 |\widehat G(k)|\ll h(1+|k|)^{-2},
 \qquad
 \|G\|_\infty+\|G'\|_2\ll h.
```

这里 $`G`$ 本身为 Lipschitz 函数，导数估计来自 Parseval。限制到半圆并伸缩，周期连接没有跳跃，故

```math
 \sum_k(1+k^2)|\widehat g(k)|^2\ll h^2 . \qquad (3)
```

## 3. 整条轨道只加同一个平移

取 $`s\ge2`$，$`Q=2^s-1`$，独立均匀取模 $`Q`$ 的 $`a`$ 和单位圆上的 $`\beta`$。定义

```math
 X=\frac1s\sum_{j=0}^{s-1} g(\beta+2^ja/Q).
```

先对平移积分，异频全消。再对网格求和，得到

```math
 \mathbb E X=\mu,\qquad
 \mathbb E|X-\mu|^2
 =\frac1{s^2}\sum_{i,j=0}^{s-1}
 \sum_{\substack{k\ne0\\Q\mid k(2^i-2^j)}}|\widehat g(k)|^2 .
```

当 $`i\ne j`$ 时沿较短方向消去二次幂，得 $`Q\mid k(2^d-1)`$，其中 $`1\le d\le s/2`$。所以 $`|k|\ge Q/(2^{s/2}-1)>2^{s/2}`$。用 (3) 估计对角与其余项得

```math
 \boxed{\mathbb E|X-\mu|^2\ll h^2/s+h^2\,2^{-s}.} \qquad (4)
```

取 $`s=\lceil h^4\rceil`$。若固定 $`c,\eta>0`$ 且逐大偶数能证明

```math
 \Pr\{X\ge -1/1152+\eta\}\ge c , \qquad (5)
```

则由 (4) 和 (2) 即得原命题。这里每次读数仍含次弧积分。估计只缩短了外层采样，也保留了问题最难的相位信息。下一步检验即使给定单端模长、局部剩余类约束与二元上界，能否区分两种符号。

[AxisHalf.lean](../lean/AxisHalf.lean) 严格核验九条声明，限标准三公理子集。其中 semicircle 证明 (1) 归约后的整段积分，另核验核的非负性、复平方、频率与整除的有限步骤。上筛、傅里叶与方差合成为纸面证明。(5) 与原题未证。
