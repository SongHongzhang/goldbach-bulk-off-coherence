# 456 · 共轭相位的平方和与单个嵌入的距离

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightRail.lean)

沿用 [455](455-height-kinglet.md) 的 $`r^N=u=(-3+\sqrt{-7})/4`$、权重 $`p_r`$、函数 $`W`$ 以及 [454](454-height-siskin.md) 的 $`x_i,c_i,k_i,z_i`$。记 $`C=\sum_{i\in S} c_i`$，$`K_t=\#\{i\in S:k_i\ge t\}`$，$`O_t=\#\{i\in S:c_i=1,k_i\ge t\}`$，$`1\le t\le N`$。

## 1. 两端的区间

用 $`p_r`$ 在各根上作加权内积。对 $`0\le a,b\le N`$，

```math
 \frac{r^a-1}{r-1}=\sum_{j=0}^{a-1}r^j,\qquad
 \frac{r^{-b}-1}{r-1}=-\bar u\sum_{j=N-b}^{N-1}r^j .
```

权重中的 $`|1-r|^{-2}`$ 正好被消掉。于是 $`r^a-1`$ 与 $`r^b-1`$ 的内积是 $`(|1-u|^2/N)\min(a,b)`$，两个负指数也一样。第一项为 $`r^a-1`$ 而第二项为 $`r^{-b}-1`$ 时，若对第二项取共轭，内积为

```math
 -\frac{|1-u|^2}N u\,(a+b-N)_+.
```

特别地，异号只在跨过端点时产生交叉项，实部为非负。

## 2. 重叠计数消失在哪个投影

在 $`j=N-t`$ 处把所有行的系数相加，得到

```math
 L_t=A_t-\bar u B_t,\quad A_t=C-O_t,\quad B_t=K_t-O_t .
```

事实上 $`c_i=1`$ 时 $`z_i=N-k_i`$，该位出现当且仅当 $`k_i< t`$。$`c_i=0`$ 时 $`z_i=-k_i`$，该位出现当且仅当 $`k_i\ge t`$。因此

```math
 \boxed{\frac{N}{|1-u|^2}\sum_r p_r |W(r)-d|^2
  =\sum_{t=1}^N (A_t^2+B_t^2+\tfrac32 A_t B_t).} \qquad (1)
```

第 $`t`$ 项等于 $`C^2+K_t^2+\tfrac32 C K_t-\tfrac72 O_t(C+K_t-O_t)`$。直接删除最后一项会把结果增大。若保留复系数，则

```math
 \Re L_t-\sqrt7\Im L_t=A_t-B_t=C-K_t,\qquad
 \sum_{t=1}^N(C-K_t)=D.
```

这个投影减去自身平均后等于 $`N^{-1}\sum_{i\in S} k_i-K_t`$，完全由移位决定。因此它的方差不能单独决定平均。

还有一条只看模长的检验。由 $`C-K_t\le A_t\le |L_t|\le A_t+B_t\le C+K_t`$ 和 [447 第 2 节](447-height-serin.md) 得

```math
 \big||L_t|-C\big|\le K_t\le t^{-2}\sum_{i\in S} k_i^2
       \ll d/N^2,\qquad N/2\le t\le N .
```

隔离中心只需末半段任一层，但尚无该层模长的独立下界。

## 3. 一个复嵌入即可测距离

回到 $`r=\exp(\mathrm i\theta/N)`$，其中 $`0<\theta<\pi`$，$`\cos\theta=-3/4`$。对 $`i\in R`$，记 $`P_i(x,z)=r^{x+z}`$ 为 454 第 3 节归一化的对角项。用四种输入，可得到

```math
 B_i(w)=\frac{P_i(x_i,z_i)-P_i(0,z_i)-w(P_i(x_i,0)-P_i(0,0))}{r-1}
        =x_i(r^{z_i}-w).
```

例如 $`w=1`$ 时，$`|B_i(1)|^2=2x_i(1-\cos(\theta z_i/N))`$。在 $`c_i=0`$ 时二阶起步，在 $`c_i=1`$ 时与 $`2(1-\cos\theta)`$ 的差为 $`O(k_i/N)`$，此处只计 $`i\in S`$。于是

```math
 \sum_{i\in R}|B_i(1)|^2
 =2(1-\cos\theta)C+O\left(\sum_{i\in S}(k_i^2/N^2+c_i k_i/N)\right)
 =\tfrac72 C+o(n/H^2)
```

由 454 第 4 节即得。要把移位一并读出，取

```math
 b=1/\theta,\qquad a=\frac{1-b\sin\theta}{1-\cos\theta},\qquad
 w=a-\mathrm i b .
```

对 $`g(y)=a(1-\cos(\theta y))+b\sin(\theta y)`$ 有 $`g(0)=0,g'(0)=1,g(1)=1`$。逐项展开平方，再按 454 第 4 节在零和一处分开即得

```math
 \boxed{\frac N2\left(\sum_{i\in R}|B_i(w)|^2-d|1-w|^2\right)
   = N\sum_{i\in S}g(z_i/N)=D+o(n/H).} \qquad (2)
```

由 [454 式 (2)](454-height-siskin.md)，待证的充分条件可取

```math
 \boxed{\sum_{i\in R}|B_i(w)|^2 \ge d|1-w|^2+
 \frac{2}{H^2}(\Delta M_{\rm arc}-n/2304).} \qquad (3)
```

背景项为 $`d`$ 量级，正性本身无法给出这个下界。这里的 $`w`$ 用于指定复嵌入下的距离，没有把它作为代数整数用于同时比较。下一步检验能否用整张矩阵的 Frobenius 范数代替只抽取第一位置的对角元，特别要控制非对角项和所用数域的高度。

Lean 核验区间长度、层系数的二次式与投影、末层界的代数步骤、弦长和距离校准。共轭平均、筛和渐近归约为纸面结果。
