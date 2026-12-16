# 357 · 双标签计数超过固定门槛的部分有多大

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightExcess.lean)

在 [345](345-height-multi.md) 里，条件高次矩的上界随矩阶增长。现在保留第二枚标签为素数的条件，得到一个与矩阶无关的截断。沿用 [343](343-height-label.md) 的标签集 $`P`$、和数 $`w`$、双标记质量 $`D_{pq}(w)`$ 与 $`W(w)=w/\varphi(w)`$。取 $`H=\log n`$，$`h=1+\log H`$。对任意 $`\nu_q\asymp1/q`$ 的标签概率，有常数 $`C`$ 使每个 $`w`$ 和每个 $`p\in P`$ 都满足

```math
 \boxed{\displaystyle
 \sum_{q\in P}\nu_q
 \left(\frac{D_{pq}(w)}{\nu_p\nu_q}-C W(w)\right)_+^2
 \ll\frac{W(w)}{H^7}.} \qquad (1)
```

常数可依赖于概率的比较常数。这里没有对第一枚标签取平均。下面写 $`W=W(w)`$。

## 1. 两份上筛和补出的禁根

取 $`D=\lfloor n^{1/1000}\rfloor`$。筛素数 $`\ell\le D`$ 都小于两枚标签。对每个整数 $`q`$，在 $`s`$ 上设置模 $`\ell`$ 的坏类，指示为 $`b_\ell(q,s)`$。

- 若 $`\ell\mid w`$，只禁 0。
- 若 $`\ell\nmid w`$ 且 $`\ell\nmid q`$，禁 0 与 $`w/q`$。
- 若 $`\ell\nmid w`$ 且 $`\ell\mid q`$，禁 0 与 $`a_\ell`$。每个这类素数独立均匀选一个非零剩余 $`a_\ell`$，所有 $`q,s`$ 共用。

末种情况不会出现在真实标签上。因为 $`w`$ 偶，禁根数 $`b_\ell^*`$ 总小于 $`\ell`$，与 $`q`$ 无关。记 $`x_\ell=b_\ell^*/\ell`$，$`\sigma_\ell=x_\ell(1-x_\ell)`$。

固定实光滑函数 $`g`$，支撑紧含于 $`(-1,1)`$，且 $`g(0)=1`$。对一组坏类指示 $`b`$ 定义

```math
 A(b)=\sum_{d\le D}\mu(d)g\left(\frac{\log d}{\log D}\right)
          \prod_{\ell\mid d} b_\ell .
```

这里 $`\mu`$ 为 Möbius 函数。用 $`F(q,s)=A(b(q,s))^2`$ 筛 $`s`$，用 $`V(q)=A((\mathbf1_{\ell\mid q})_\ell)^2`$ 筛 $`q`$。未命中任何坏类时，相应的平方等于 1。完整剩余类平均记为 $`\mathbb E`$，模数可取所有筛素数之积。写

```math
 \alpha=\mathbb E_s F(q,s),\qquad
 U(q,s)=F(q,s)-\alpha
 =\sum_{1< d\le D^2} c_d\prod_{\ell\mid d}(b_\ell-x_\ell).
```

只取平方自由 $`d`$。上式因 $`b_\ell^2=b_\ell`$ 成立。对固定 $`q`$，各坏类在均匀 $`s`$ 下独立，故 $`\alpha,c_d`$ 都与 $`q`$ 及补根无关。

## 2. 带权正交和

我们需要

```math
 \mathbb E_q V\ll H^{-1},\qquad
 \alpha\ll W H^{-2},\qquad
 \sum_{d>1} c_d^2\prod_{\ell\mid d}
        \sigma_\ell(1+6/\ell)\ll W H^{-2}. \qquad (2)
```

给出证明，以保留最后一项的权。对 $`e^x g(x)`$ 作 Fourier 反演，用快速衰减的 $`f`$ 使 $`g(x)=\int_{\mathbb R}f(t)e^{-(1+it)x}\,dt`$。置 $`z_\ell(t)=1-\ell^{-(1+it)/\log D}`$。则 $`A`$ 是

```math
 \prod_{\ell\le D}\big(1+(z_\ell(t)-1)b_\ell\big)
```

对 $`f(t)\,dt`$ 的积分，因超出截点的项在积分后为零。

在中心化乘积基上取加权平方范数，权如 (2)，含常数项且允许复系数。单个因子 $`1+(z-1)b_\ell`$ 的平方范数为

```math
 |1+x_\ell(z-1)|^2+(1+6/\ell)\sigma_\ell|z-1|^2
 =1-x_\ell+x_\ell|z|^2+(6/\ell)\sigma_\ell|z-1|^2 .
```

对 $`A`$ 用 $`z=z_\ell(t)`$，对 $`A^2`$ 的二重积分用 $`z=z_\ell(t)z_\ell(u)`$。两种情形都有 $`|z|\le4`$，故末项为 $`O(\ell^{-2})`$。全乘积的范数平方等于各因子范数平方之积。提出 $`\prod(1-x_\ell)\ll W/H^2`$，这是 Mertens 乘积与 $`1-2/\ell\le(1-1/\ell)^2`$ 的推论。剩余乘积至多为 $`1+|t|+|u|`$ 的固定次幂乘常数。事实上

```math
 |z_\ell(t)|\le\min(2,(1+|t|)\log\ell/\log D),
```

在 $`D^{1/(1+|t|)}`$ 处分割，下段用 $`\sum_{\ell\le X}\log\ell/\ell\ll\log X`$，上段素数倒数和为 $`O(1+\log(1+|t|))`$。乘积中的另一因子按 2 控制即可。用积分三角不等式和 $`f`$ 的快速衰减得到 (2) 的第二、三项，其中第二项是对 $`A`$ 的普通平方范数估计。改用每处只禁 0 的 $`A`$ 得第一项。

## 3. 在完整剩余类上先算方差

对任意正整数 $`M`$，有

```math
 \mathbb E_{a,q,s}\, V(q)
    \left|\sum_{j=0}^{M-1}U(q,s+pj)\right|^2
       \ll MW/H^3. \qquad (3)
```

这里 $`a`$ 指所有补根。按 $`s`$ 展开归一化 Fourier 系数。第 1 节每个 $`d`$ 对应的乘积只含既约分母恰为 $`d`$ 的频率，因为每个中心化因子在零频率为零。不同 $`d`$ 正交。

固定 $`q`$ 在各筛素数处是否为零。即使这样条件化，第二根存在时仍在非零剩余类上均匀，且各处独立。这正是补根的用途。$`V(q)`$ 仅依赖已固定的整除事件。单处任一非零频率的 Fourier 系数的模平方，条件平均为

```math
 \frac1{\ell^2}\quad(\ell\mid w),\qquad
 \frac{2-2/(\ell-1)}{\ell^2}\quad(\ell\nmid w).
```

后式来自非平凡加性特征在非零元上的平均。两式都至多为 $`\sigma_\ell(1+6/\ell)/\ell`$。按中国剩余定理相乘后，对每个 $`d>1`$ 使用

```math
 \sum_{\substack{0\le u< d\\(u,d)=1}}
 \left|\sum_{j=0}^{M-1}\exp(2\pi iupj/d)\right|^2\le dM.
```

因 $`p`$ 与 $`d`$ 互素，先删去整周期，再放宽到全部频率并用正交性。合并 (2) 即得 (3)。若此时才限制 $`q`$ 为素数而之前没有保留 $`V`$，就少了 $`H^{-1}`$。

## 4. 从完整剩余类转到真实矩形

按 [345](345-height-multi.md) 分 $`Q\le q<2Q`$，取 $`M=\lceil n/(pQ)\rceil\ge H^8`$。对真实标签，写 $`N_q=nD_{pq}(w)/H^2`$。每个配对 $`pr+qs=w`$ 满足 $`1\le s\le Mp`$，且不命中所设坏类。$`q=p`$ 时没有配对。对整数 $`q`$ 令

```math
 E_q=\sum_{\substack{1\le s\le Mp\\qs\equiv w\bmod p}} U(q,s).
```

若 $`p\mid q`$，因 $`p\nmid w`$，内和为空。其余每列恰有 $`M`$ 项。因此对真实 $`q`$ 总有 $`N_q\le M\alpha+E_q`$。现在才利用平方的非负性，把真实标签上的 $`E_q^2`$ 之和放宽到整个倍长段的 $`\mathbb E_a V(q)E_q^2`$ 之和。

展开平方写 $`s'=s+pt`$。每个 $`|t|< M`$ 留下高为 $`(M-|t|)p`$ 的平移矩形。对 $`V(q)U(q,s)U(q,s+pt)`$ 用原始除数和展开，共 $`O(D^6)`$ 项，系数有界，每项只依赖模某个 $`d\le D^6`$ 的两坐标。逐个剩余类用 [176 式 (3)](176-twin-rough.md)，每项至多 $`D^{12}`$ 对类。该矩形估计只需 $`p\nmid w`$、步长与 $`p`$ 互素，平移只改变非零频率的相位。这里 $`(Q+Mp)/p\ll n^{1/3}`$，$`p^{3/4}\le n^{3/8}`$，故总误差

```math
 \ll M D^{18} n^{3/8}H^2.
```

这一项保留到第 5 节归一化后再估计。主项为

```math
 Q\frac{p-1}{p}\sum_{|t|< M}(M-|t|)
       \mathbb E_{a,q,s} V(q)U(q,s)U(q,s+pt)
 \ll QMW/H^3 .
```

最后一步就是 (3)，用完整剩余类的平移不变性。

## 5. 合并各段

由 $`\nu_q\asymp 1/q`$，核至多为 $`C_0 H^2N_q/M`$。选择 $`C`$ 吸收 $`C_0 H^2\alpha/W`$。每段对 (1) 左边的贡献至多

```math
 \ll \frac{H^4}{QM^2}
 \left(\frac{QMW}{H^3}+MD^{18}n^{3/8}H^2\right)
 \ll \frac{HW}{M}+n^{-1/10},
```

其中 $`QM\ge n/p\ge\sqrt n`$。各段的 $`1/M`$ 之和由倍长求和至多为 $`O(H^{-8})`$，误差共 $`O(H)`$ 段。故 (1) 成立。

核截到 $`CW`$ 后，任一固定首标签的平均绝对损失至多为 $`O(\sqrt{W}H^{-7/2})`$。对中心和所有移位合并，因 $`W\ll h`$，把 [346](346-height-cayley.md) 的输入截在 $`[-C' h,C'h]`$ 内仍只损失 $`o(1)`$，这里还用了 [343](343-height-label.md) 的单标记界和主弧界。固定网格下表长降为 $`O(h)`$。这只控制大计数，尚未确定中心与移位之差的符号。

[HeightExcess.lean](../lean/HeightExcess.lean) 严格核验十一条有限声明，含局部权的实数恒等式、频率界合并、超额截断与误差换算。光滑筛、Fourier 估计、矩形计数与渐近推论为纸面证明。原题未证。
