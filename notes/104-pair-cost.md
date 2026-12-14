# 104 · 保留素数支撑时，改变中心的最小代价

2026-12-14 · [题面](../README.md) · [对角能量](003-energy.md) · [短窗](103-mirror-kernel.md) · [Lean](../lean/PairCost.lean)

[002](002-pair-model.md) 的改权破坏了对角的常数项。现在保留原题每一个入选素数，保持总质量，让归一化对角只变 $`o(1)`$，仍能使次弧积分下降固定幅度。下面算出所需平方改变量的锐常数。**这个构造改变了素数权，不能反驳原题。**

## 1. 哪些偶数和哪些权

令 $`P=P_n`$、$`w(p)=\log p`$，所有权都在 $`P`$ 外补零，$`J_b`$ 表示只把题面里的素数权换成 $`b`$。记

```math
 H=\log n,\quad h=\log H,\quad k=\log h,\quad t=\log k,\quad
 S_*=\frac{2e^\gamma h t}{k},\quad v=\frac1n\sum_{p\in P}(b(p)-w(p))^2.
```

取 [096](096-step-recovery.md) 中以自身 $`n`$ 为尺度的 $`D`$。称偶数 $`n`$ 满足条件 $`E`$，若在 $`n`$ 和全部 $`n\pm2^j`$ 上都有 $`|D|\le n^{-1/20}`$。由 [100 第 2 节](100-shift-ratio.md) 的项目 Main 均方，区间 $`[X,2X]`$ 中不满足条件的偶数至多 $`X^{3/5+o(1)}`$ 个。确实，改用共同分母 $`X`$ 只改常数，每个固定移位是单射，移位数为对数量级。

固定任意 $`c>0`$。纸面结论为

```math
 \liminf_{\substack{n\to\infty,\ 2\mid n\\ E(n)}}
 \ \inf_{\substack{b>0\ {\rm on}\ P,\ \sum b=\sum w\\[3pt]
 v\le c^2/(4S_*)}}\frac{J_b}n=-c .\qquad (1)
```

在这个预算内总有 $`\sum b^2/n=H-1+o(1)`$。尤其可取 $`c>1/1152`$，使改权后的量违反题面下界。条件 $`E`$ 仅用于 (1) 的极限和例子。下两节的估计对每个充分大偶数都适用。

## 2. 限制在素数上的主弧算子

对支撑在 $`P`$ 上的任意复列 $`u`$，记 $`S_u(\alpha)=\sum u(p)e(p\alpha)`$。在题面主弧上有

```math
 \int_{\mathfrak M_n}|S_u|^2\le H^{-1+o(1)}\sum_{p\in P}|u(p)|^2 .\qquad (2)
```

置 $`Q=Q_n`$。把每条弧分成长度 $`1/n`$ 的格子，可向外补齐。对固定 $`0\le z\le1`$，格点为 $`\alpha+(j+z)/n`$，其中 $`\alpha=a/r`$ 遍历分母 $`r\le Q`$ 的既约圆周点，$`|j|\le Q/r+1`$。以 $`\sqrt{\log p}\, e(p(\alpha+(j+z)/n))`$ 为各行，计算行之间的 Gram 矩阵并除以 $`n`$。由 [001 第 2 节](001-multiples-of-six.md) 同一小模数估计得到

```math
 G_{\alpha j,\beta l}=\mathbf1_{j=l}\frac{\mu(d)}{\varphi(d)}
 +O_A(H^{-A}),\quad d=\text{分数 }\alpha-\beta\text{ 的既约分母}.
```

这里 $`d\le Q^2`$，可把 Siegel–Walfisz 的模数范围扩大到对数的第六次幂并任取对数节省。分部求和代价 $`O(Q)`$，主项含 $`\int_0^1 e((j-l)x)\,dx`$。误差矩阵的行和任意小，因为行数 $`O(Q^2)`$。

对主矩阵用权 $`1/r`$ 的 Schur 检验。固定 $`\alpha`$ 和列分母 $`q`$，令 $`g=(r,q)`$、$`m=[r,q]`$。则 $`1/d=(aq/g-br/g,m)/m`$。任何公共素因子必须在 $`q,r`$ 中有相同的正赋值，否则分子模该素数非零。按公因子展开，能出现的每个约数 $`s`$ 都整除 $`q`$，且 $`(s,r/g)=1`$。满足条件的 $`b`$ 至多 $`q/s`$ 个，故

```math
 \sum_{b\bmod q}^{*}\frac{|\mu(d)|}{\varphi(d)}
 \ll h\,\frac{q\tau(q)}m,\qquad
 \sum_{q\le Q}\frac1q\,h\,\frac{q\tau(q)}m
 \le\frac{H^{o(1)}}r .
```

最后使用 $`\sum_{q\le Q}(q,r)/q\le\tau(r)(1+\log Q)`$。所以矩阵范数至多 $`H^{o(1)}`$。将行矩阵作用在 $`u(p)/\sqrt{\log p}`$ 上，积分 $`dz/n`$，用 $`\log p>H/3`$ 得 (2)。

## 3. 一阶项只剩中心配对

令 $`\delta=b-w`$，$`z_p=w(n-p)`$。对任意实权有

```math
 \frac{J_b-J_w}n
 =\frac2n\sum_{p\in P}\delta(p)z_p+
 O\left(v+H^{-1/2+o(1)}\sqrt v\right).\qquad (3)
```

关于 $`\delta`$ 的二次项由全圆 Parseval 和乘子至多 2 直接控制。线性项中的截平部分至多 $`O(H^{-3/2}\sqrt v)`$，整个主弧部分由 (2) 两次和 Cauchy 控制。全圆的常数乘子给出右侧主项，剩下余弦平均。

写 $`U=\{n\pm 2^j:1\le j\le L_n\}`$、$`N=|U|`$。所需的是

```math
 \frac1n\sum_{p\in P}\left(\frac1N\sum_{u\in U} w(u-p)\right)^2
 \ll H^{-1+o(1)} .\qquad (4)
```

展开平方。相同 $`u`$ 由 [003 第 2 节](003-energy.md) 的两素数筛给 $`O(h/N)`$。不同的 $`u,u'`$ 要求 $`p,u-p,u'-p`$ 都是高素数。沿用该节的大筛，对 $`\ell\le n^{1/32}`$ 禁止 $`0,u,u'`$，不同类数记为 $`\nu_\ell`$。若全禁则无解。否则只有 $`\ell\mid uu'(u-u')`$ 才可能少于三类。

具体地，平方自由分母限制在 $`\sqrt n`$ 内，筛分母总权至少为完整乘积 $`\prod(1-\nu_\ell/\ell)^{-1}`$ 的一半，因为相应的 $`\log d`$ 期望至多 $`6\log(n^{1/32})`$。完整乘积至少为常数倍的 $`H^3/h^3`$，由未碰撞处与 $`(1-1/\ell)^{-3}`$ 比较，再用 $`|uu'(u-u')|\ll n^3`$ 及 003 的小素因子乘积界。故每对至多有 $`O(nh^3/H^3)`$ 个解。乘 $`H^2`$ 即得 (4)，再用 Cauchy 得 (3)。

## 4. 最省平方质量的方向

以下要求等质量，即 $`\sum\delta=0`$。令 $`\bar z`$ 为 $`z`$ 在 $`P`$ 上的平均，$`Z=\sum_{p\in P}(z_p-\bar z)^2/n`$。有

```math
 Z=R_w(n)/n+O(h^2/H).\qquad (5)
```

确实，$`\sum z_p^2-R_w(n)`$ 等于配对位置上 $`\sum(w(p)-w(n-p))^2/2`$，由 003 的 $`\sum_{p\in P}(w(p)-H)^2\ll n/H`$ 控制。又 $`\sum z_p\ll nh/H`$，$`|P|\asymp n/H`$，减平均的代价符合 (5)。

对任意实数 $`s`$，恒有

```math
 \frac1n\sum_{p\in P}(\delta(p)+s(z_p-\bar z))^2
 =v+\frac{2s}n\sum_{p\in P}\delta(p)z_p+s^2 Z .
```

于是 (3) 的线性主项下界为 $`-2\sqrt{vZ}`$。当 $`Z>0`$，取 $`\delta(p)=-\sqrt{v/Z}(z_p-\bar z)`$ 达到这个下界，暂时没有要求正性。在任何 $`v=o(1)`$ 的等质量改权下，归一化对角改变量为

```math
 v+\frac2n\sum_{p\in P}(w(p)-H)\delta(p)
 =v+O(\sqrt{v/H}).
```

由此也能读出稳定性。若 $`Z\to\infty`$，$`(J_b-J_w)/n=-c+o(1)`$ 且 $`vZ\le c^2/4+o(1)`$，则 $`vZ\to c^2/4`$。取 $`s=c/(2Z)`$，完成平方的左端为 $`o(1/Z)`$。

## 5. 把锐方向放回真实中心

在条件 $`E`$ 下，补去低素数和高次幂，结合 [096 式 (2)](096-step-recovery.md)，有

```math
 Z=\mathfrak S(n)+o(1),\qquad J_w/n=\Delta(n)+o(1),\qquad
 \Delta(n)=\mathfrak S(n)-M_w(n)/n\ge-o(1).
```

若 $`\mathfrak S(n)\le S_*`$，第 4 节给出 (1) 的下界。若超过 $`S_*`$，由 $`n/\varphi(n)\ge\mathfrak S(n)`$ 和 [044 式 (2)](044-prime-tail.md) 取参数 0，最终 $`\Delta(n)\ge k^2`$。由于 $`\mathfrak S(n)\ll h`$，在指定预算内下降最多 $`O(\sqrt{k/t})+o(1)`$，不足以抵消这部分损失。

反过来，需要使 044 的构造同时满足 $`E`$。固定 $`a>1`$，对大尺度 $`X`$ 用 $`X`$ 计算 $`H,h,k,t`$，令

```math
 g=2h(t-a)/k,\qquad y=e^g,\qquad W=\prod_{p\le y}p .
```

有 $`y=H^{o(1)}`$、$`W=X^{o(1)}`$，故 $`[X,2X]`$ 内几乎全部 $`W`$ 的倍数都满足 $`E`$。在这些倍数上，$`\sum_{p\mid n,p>y}1/(p-1)`$ 的均值为 $`O(1/y)`$，因为 $`n/W`$ 被 $`p`$ 整除的比例至多 $`O(1/p)`$。可以同时要求这个和小于 $`y^{-1/2}`$。于是 $`\mathfrak S(n)\sim e^\gamma g\sim S_*`$，把 $`X`$ 换回 $`n`$ 不改变等价式。

最后核对绝对截尾。按 [008](008-divisors.md) 的独立选入模型，附加素因子改变尾概率至多 $`y^{-1/2}`$。对初段素数用 044 式 (4)，以 $`X`$ 的截点为下界，尾概率至多

```math
 \exp(-k+(1-a+o(1))k/t).
```

乘 $`O(g)`$ 仍趋零，008 第 1 节的边界误差也只有 $`O((1+g)/h)+o(1)`$。故 $`\Delta(n)=o(1)`$。在这些中心取 $`v=c^2/(4S_*)`$ 和第 4 节的最优方向。因 $`\sqrt{v/Z}=O(1/S_*)`$ 且 $`|z_p-\bar z|\le H`$，所有权仍为正，甚至 $`b(p)/w(p)\to1`$ 一致成立。此时 $`J_b/n=-c+o(1)`$，证明 (1)。

## 6. 核验范围

[PairCost.lean](../lean/PairCost.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。

| 定理 | 核验内容 |
| --- | --- |
| BOC.PairCost.variance、BOC.PairCost.exchange | 去平均的平方和及配对位置交换的平方差 |
| BOC.PairCost.completion、BOC.PairCost.optimal | 等质量时完成平方及最优线性下界的平方形式 |
| BOC.PairCost.attain | 候选方向的零和、配对值与平方代价 |

主弧算子、大筛、典型中心与极限均为纸面推导。这里只保持了零位移对角的常数项，未检验全部短窗。下一步检验 (3) 的二次项中，除中心反射外是否仍有常数量级的算子。
