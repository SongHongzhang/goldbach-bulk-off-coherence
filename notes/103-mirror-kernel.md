# 103 · 同一短窗里的反射、差相关与单步符号

2026-12-14 · [题面](../README.md) · [移位放大](102-shift-tilt.md) · [Lean](../lean/MirrorKernel.lean)

对指定的偶数和全部二次幂移位，可以用同一批等差数列计算两种反射能量。两者的共同主项能精确到常数，差值保留单步偏差的符号。下面的均方估计只用 [095](095-half-arc.md) 的项目 Main 输入。

## 1. 固定端点与反射

令 $`H=\log n`$，$`a(x)=(\Lambda(x)-1)\mathbf1_{1\le x< n}`$。用 $`T_r a(x)=a(x-r)`$、$`R_v a(x)=a(v-x)`$ 表示平移和反射。固定非零实光滑紧支撑函数 $`\psi`$，令

```math
 \phi(z)=\frac{\int\psi'(x)\psi'(x+z)\,dx}{\int\psi'(x)^2\,dx}.
```

于是 $`\phi`$ 偶且光滑紧支撑，$`\phi(0)=1`$、$`\int\phi=0`$、$`\widehat\phi\ge0`$。固定 $`t,\kappa>0`$，要求 $`2t+\kappa<1/2`$。取

```math
 Y=n^{1-\kappa},\quad T=n^t,\quad Q=Y/T,\quad Q< q\le2Q,\quad U=Y/q .
```

对素数 $`q`$ 和有限支撑的实列定义

```math
 B_q(f,g)=\frac1n\sum_{x\equiv y\bmod q} f(x)g(y)\phi((x-y)/Y).
```

把每个剩余类分别写成平移函数 $`\psi'`$ 的平方积分可知，此型半正定，且同时平移或同时反射不变。定义

```math
 \begin{aligned}
 D(v)&=\frac1n\left(\sum_{x+y=v,\ x,y\ge1}\Lambda(x)\Lambda(y)-v\mathfrak S(v)\right),\\[3pt]
 C(r)&=\frac1n\sum_{1\le x,x+r< n}\Lambda(x)\Lambda(x+r)
             -(1-|r|/n)\mathfrak S(|r|)\quad(0<|r|< n).
 \end{aligned}
```

对任意预定的 $`O(H^A)`$ 个整数 $`|r|\le 3\sqrt n`$，存在只依赖参数的 $`\epsilon>0`$，除比例 $`O(n^{-\epsilon})`$ 的素数外，同时有

```math
 \begin{aligned}
 B_q(a,R_{n+r}a)&=D(n+r)+O(n^{-\epsilon}),\\[3pt]
 B_q(a,T_r a)&=C(r)+O(n^{-\epsilon})\quad(r\ne0),\\[3pt]
 B_q(a,a)&=b_q+O(n^{-\epsilon}),\qquad
 b_q=H-1-\log U+c_\phi .
 \end{aligned}\qquad (1)
```

常数 $`c_\phi`$ 在第 4 节给出。特别地，$`B_q(a\pm R_n a,a\pm R_n a)/2=b_q\pm D(n)+O(n^{-\epsilon})`$。

## 2. 为什么要一起减去 1

两端都截在 $`[1,n-1]`$。先只用 $`\Lambda`$。当 $`x+y=n+l`$ 或 $`x-y=l`$，除以 $`n`$ 后的主项分别为

```math
 (1-|l|/n)\mathfrak S(n+l),\qquad (1-|l|/n)\mathfrak S(|l|).
```

这里 $`|l|\le n/2`$，差相关去掉 $`l=0`$。两列余项各自的平方和至多 $`n^{1/2+o(1)}`$。确实，在 [100 第 2 节](100-shift-ratio.md) 中将极点积分区间改为 $`[0,1]`$，095 第 2 节的截断也作同一调整。对和用 $`S^2-B^2`$，对差用 $`|S|^2-|B|^2=\Re((S-B)\overline{S+B})`$。后者的极点积分是区间重叠长度。延长分母和积分的误差只用到非零整数频率的约数界。和在 $`l=r`$ 的余项与 $`D(n+r)`$ 相差 $`O(n^{-1/2}H^2)`$，由遗漏的端点个数直接得到。

行中 $`l=r+kq`$。固定 $`r`$，所有 $`k\ne0`$ 的这些落点按 $`(q,k)`$ 互异，因为 $`|k|\ll T< Q`$。每行至多 $`O(T)`$ 项，故加权余项在素数上的均方至多

```math
 n^{1/2+o(1)}T/Q=n^{2t+\kappa-1/2+o(1)}.
```

将权换为 $`a`$。由 095 第 2 节主特征在零频的前缀估计，每个落点多出 $`-(1-|l|/n)+O(n^{-1/2}H^2)`$。这个估计在任意子区间成立，可先对每个前缀用其自身长度再相减。因此两种相关都只须处理

```math
 \sum_k \phi(k/U)(1-|r+kq|/n)(\mathfrak S(|b+kq|)-1),\qquad
 b=n+r\ \text{或}\ b=r.\qquad (2)
```

差的 $`r=0`$ 时去掉 $`k=0`$，单独加回 $`\sum a(x)^2/n=H-2+O(n^{-1/2+o(1)})`$，由同一前缀估计分部求和并扣除高次素数幂即可。

在绝对值中删去 $`r`$ 只花 $`O(Tn^{-1/2+o(1)})`$。剩余尖点的贡献是 $`-Y/n`$ 乘以将 $`\phi(x)`$ 换成 $`|x|\phi(x)`$ 后的无端点和。后者为 $`O(n^{o(1)})`$。为看清这点，用 [004](004-truncation.md) 的展开

```math
 \mathfrak S(|v|)=2C_2\sum_{2d\mid v} f(d),\qquad
 f(d)=\prod_{p\mid d}(p-2)^{-1},\quad C_2\sum_d f(d)/d=1 .
```

$`d`$ 遍历奇平方自由数，$`C_2=\prod_{p>2}(1-(p-1)^{-2})`$。截在 $`2n`$，$`q\nmid d`$ 时每个同余类按变差求和，得积分乘 $`U/(2d)`$ 加 $`O(1)`$。指标 $`k=0`$ 在尖点权中为零。所有 $`q\mid d`$ 的贡献至多 $`Tn^{o(1)}/q`$，积分主项的尾部至多 $`Tn^{-1+o(1)}`$。主项与 (2) 中的减项抵消。这说明若直接用未中心化的权，两种相关都会多出

```math
 -\frac{Y^2}{nq}\int_{\mathbb R}|x|\phi(x)\,dx+O(n^{-\epsilon}).
```

这是正修正，两次分部积分给出 $`-\int|x|\phi(x)\,dx=2\int\psi^2/\int(\psi')^2`$。例如 $`Q=n^{0.95},Y=n^{0.96}`$ 时它趋于零，扩大窗口后不能一概略去。

## 3. 非零中心的奇异级数消去

现在 $`b\ne0`$，支撑内 $`b+kq`$ 不为零。证明

```math
 \mathbb E_q\left|\sum_k\phi(k/U)\mathfrak S(|b+kq|)\right|^2
 \ll n^{o(1)}(T^{-1}+T^3/Q).\qquad (3)
```

常数列的和由 Poisson 求和任意省幂。第 2 节中取 $`d\le T^{3/2}`$，更大的除数逐个落点用约数界，合计 $`O(T^{-1/2}n^{o(1)})`$。留下的 $`d`$ 都与 $`q`$ 互素。对每个 $`d`$，Poisson 给出

```math
 \sum_{2d\mid b+kq}\phi(k/U)
 =\frac U{2d}\sum_{j\ne0}\widehat\phi(jU/(2d))e(-jb\bar q/(2d)).
```

逆元按模 $`2d`$ 取。这里采用负号 Fourier 变换。每个权连同它在 $`Q< q\le2Q`$ 上的总变差都被 $`O_A((T/d)(1+|j|T/d)^{-A})`$ 控制。

扩大平方和到全部整数 $`q`$，每个 $`d`$ 在 $`(q,2d)>1`$ 时按零计算，平均损失 $`O(H)`$。展开平方，令 $`d=gc,d'=gc'`$，$`(c,c')=1`$。逆元相位的周期为 $`M=2gcc'`$ 的因子。在任意子区间上，完整周期给 Ramanujan 和，余下不足一周期直接计数。除以 $`Q`$ 后的界为常数倍的

```math
 \frac{(M,b(jc'-j'c))}{M}+\frac M Q
 \le \frac{(c,bj)}c\frac{(c',bj')}{c'}+\frac{2T^3}Q .
```

对变权分部求和。含 $`f(d)`$ 的系数绝对值总和只有 $`n^{o(1)}`$。第一项用 $`\sum_{1\le j\le Z}(c,bj)\le Z\tau(c)(c,b)`$，按 $`|j|`$ 二进分段。固定 $`g`$，单边总贡献至多

```math
 n^{o(1)}\sum_{c\le T^{3/2}/g}
  \frac{(c,b)}{gc^2}\min(1,gc/T)
 \ll n^{o(1)}\min(1/g,1/T).
```

最后一步按 $`b`$ 的约数展开公因子，在 $`c=T/g`$ 分段。两边相乘再对 $`g`$ 求和即得 (3)。因 $`4t+\kappa<1`$，第 2 节与 (3) 的误差都有幂次节省。Markov 不等式与并集界允许第 1 节所列的全部移位。

## 4. 差为零时的常数

在 (2) 的非零 $`k`$ 上，$`\mathfrak S(|kq|)`$ 可改为 $`\mathfrak S(|k|)`$，误差 $`O(Tn^{o(1)}/q)`$。下面给出一个只需实变量求和的常数公式。令

```math
 A(x)=\sum_{j\ge1}\phi(j/x),\qquad
 c_\phi=-\gamma+2\int_0^\infty
 \left(A(1/y)+\tfrac12\mathbf1_{y\le1}\right)\frac{dy}y .
```

$`\gamma`$ 为欧拉常数。Poisson 求和给出 $`A(x)=-1/2+O_N(x^{-N})`$，余项求导后亦然。$`x`$ 充分小时 $`A(x)=0`$。因此上式的被积函数连同 $`1/y`$ 在内有界变差。把调和和拆出，再按网格 $`1/X`$ 取 Riemann 和，得到

```math
 2\sum_{m\ge1}m^{-1} A(X/m)=-\log X+c_\phi+O(1/X)\qquad(X\ge1).
```

为代入奇异级数，将其系数写成 Dirichlet 卷积 $`\mathbf1*(m\mapsto1/m)*g`$。由第 2 节，$`g`$ 的级数为

```math
 2C_2\,2^{-s}(1-2^{-s-1})
 \prod_{p>2}(1+p^{-s}/(p-2))(1-p^{-s-1}).
```

展开局部因子即得 $`\sum |g(l)|l^{1/4}<\infty`$。在 $`s=0`$ 处，连同 $`C_2`$ 的奇素因子各取值 1，导数各为零，2 处也一样。故 $`\sum g(l)=1`$、$`\sum g(l)\log l=0`$。代入 $`X=U/l`$，$`l>U`$ 时用左侧有界且对足够小的 $`X`$ 为零，得到

```math
 \sum_{k\ne0}\phi(k/U)\mathfrak S(|k|)=-\log U+c_\phi+O(U^{-1/4}).
```

常数减项在去掉零点后贡献 $`1+O_N(U^{-N})`$，与 $`H-2`$ 合并即为 (1)。

## 5. 单步的方向

记 $`\|f\|_q^2=B_q(f,f)`$。对 $`h=2^j`$，取 $`x=a-T_h a`$、$`y=R_{n+h}x`$。展开四项，用平移不变性，有

```math
 \begin{aligned}
 \frac{\|x-y\|_q^2-\|x+y\|_q^2}{8}
 &=-\frac12 B_q(x,y)\\[3pt]
 &=D(n)-\frac{D(n+h)+D(n-h)}2+O(n^{-\epsilon}).
 \end{aligned}\qquad (4)
```

差分改变了奇偶的方向。由 [096 式 (2)](096-step-recovery.md)，对 (4) 取步长平均并加回 $`\mathfrak S(n)-M_n(n)/n`$，得到题面的 $`J(n)/n+o(1)`$。每个保留的素数都给出这一结论。

正性本身仍不够。抽象地令两列平移的各自 Gram 矩阵为 $`b_q I`$，交叉矩阵为 $`-cI`$。只要 $`|c|\le b_q`$ 就是半正定的，因每个坐标的二次型都是 $`b_q(u^2+v^2)-2cuv`$。取 $`c=1/100`$，可让中心为负而全部非零移位偏差为零。这个矩阵例子只检验正性。它没有构造真实素数。

若直接用 [002](002-pair-model.md) 在 6 的倍数上改动高素数，差的零位能量会上升 $`R_\Lambda(n)/n+o(1)`$，中心反射等量下降。由 [003](003-energy.md) 的守恒式和非中心误差可知，补入低素数、高次幂以及每个落点的常数交叉项，各花 $`O(n^{-1/2}H^{5/2})`$，行长 $`O(T)`$ 后仍趋于零。于是偶能量不动，奇能量上升两倍。下一步检验保持真实支撑且零位能量只变 $`o(1)`$ 的改权。

## 6. 核验范围

[MirrorKernel.lean](../lean/MirrorKernel.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.MirrorKernel.split、BOC.MirrorKernel.edge | 对称双线性型的奇偶展开及 (4) 中的符号与系数 |
| BOC.MirrorKernel.obstruction | 每个有限实向量组上的上述二次型非负 |
| BOC.MirrorKernel.baseline | 奇素局部因子的值及一阶项抵消 |
| BOC.MirrorKernel.exponents | 各误差指数严格为负 |

短窗均方、渐近常数与移位代入均为纸面推导。未从这些条件推出原命题。
