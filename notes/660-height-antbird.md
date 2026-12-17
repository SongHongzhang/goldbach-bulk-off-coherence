# 660 · 临界秩与未标记移位的旧计算（已勘误）

> **[第 661 轮勘误](661-height-kakapo.md)**　原式 (1)、(2) 与随后的首项结论均撤回。旧推导把只在整群成立的消去用于前缀。以下存留原文供对照。

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightAntbird.lean)

沿用 [658](658-height-hillstar.md) 的 $`I_n,F,N,w_i`$ 及 [659](659-height-leafbird.md) 的 $`S,\Delta,r_*`$。固定 $`0< \kappa< 1`$，限于 $`\Delta\ge\kappa S`$。记

```math
 A=\mathbb A_s S_{n+s}/n,\qquad m_*=r_*/2,\qquad
 W_0=\sum_{x:B(x)=0}U(n-x)F(x).
```

这里 $`m_*`$ 指反向最优值，与 [657](657-height-coquette.md) 第 3 节的正向参数分开。记 $`t_n=\mathfrak S(n)-a_0(n)+1/2304`$。**纸面定理**为

```math
 \boxed{\frac Hn\sum_{m_*< i\le N}(w_i+1/V)
 =\frac Hn(W_0+N/V)+t_n/2
 +\left(-J(n)/n-1/2304\right)_++o(1).} \qquad (1)
```

进而

```math
 \boxed{(A/2-o(1))\,nV/H\le N-m_*
 \le(A+o(1))\,nV/H .} \qquad (2)
```

特别是当 $`S\to\infty`$ 时，$`r_*=2N(1+O(1/S))`$。未加权计数 $`N`$ 可以给出秩的首项，但 (1) 所需的尾部权仍须算到常数精度。

## 1. 首次达到最优的条件

设 $`e_*=(b_P+b_R)_+`$。在此范围 $`b_R< 0<b_P`$，由 [656](656-height-guan.md) 式 (1)，$`r_*`$ 必为偶数，且 $`m_*`$ 是首个使 $`G_{RP}(m)\ge b_P-e_*`$ 的整数。由 658，$`m_*\le N`$。步增量至多 $`K=4L`$，乘 $`\lambda`$ 后是 $`o(1)`$，所以

```math
 \lambda G_{RP}(m_*)=\lambda b_P-\lambda e_*+o(1).
```

这里 $`\lambda e_*`$ 由 [652 式 (2)](652-height-lyrebird.md) 给出。若先用已知的粗数类净额作阈值，实际读到的是

```math
 b_P-e_*=-b_R-(-b_P-b_R)_+.
```

右端扣的是总净额的负部，与所求正部方向相反。

## 2. 消去中心标记

按 652 在 $`P`$ 类展开，利用 $`\sum_x\delta(x)=0`$，有

```math
 \lambda b_P=\frac Hn\left(\sum_{i\le N}w_i-W_0\right)-t_n/2+o(1).
```

这是因为在长素数反射位置上，$`B-F`$ 在 $`I_n`$ 外恰为 $`-F`$。将 658 式 (1) 分别用于 $`N`$ 和 $`m_*`$，相减再代入上式，即得 (1)。特别注意，右侧补的是 $`N/V`$，因为尾部左侧的每个位置也计了 $`1/V`$。

## 3. 还剩多少个位置

658 第 3 节给

```math
 \lambda G_{RP}(N)=S HV/2+o(HV),\qquad
 \lambda b_P=(S-A)HV/2+o(HV).
```

又 $`\lambda e_*=O(h)`$，故尾部满足

```math
 \sum_{m_*< i\le N}\left(\frac{w_i}H+\frac1{HV}\right)
 =(A/2+o(1))\,nV/H.
```

每项至多 $`1+o(1)`$。除去 658 第 1 节的 $`o(n/H^2)`$ 个例外，每项至少 $`(\log Y)/H-1/h^2=1/2-o(1)`$，因为至少有一个标记。例外也绝对有界。由 $`A\asymp1`$ 得 (2)。全量同理有 $`N\asymp nSV/H`$，最后的相对估计随即成立。

**尚未解决的方向。** 临界秩仍按最优费用定义，不能把 (1) 当作独立上界。下一步检验能否借用同一批素数端，把 $`W_0`$ 按粗数与非粗数拆开，保留移位出现时的符号，用不依赖最优费用的前缀门槛判断尾部。

Lean 核首次过线、正负部、尺度、消去和个数夹界。解析、排序及矩阵归约为纸面。
