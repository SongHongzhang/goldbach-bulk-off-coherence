# 809 · 真实素数在窄窗负一类上的折叠方差

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightPrimeFold.lean)

[808 式 (3)](808-height-mirrorband.md) 需要一张折到许多大分母后接近常量的表。对真素数，先把常量改成互素余类上的均值，局部因子就全部抵消，留下素数与自身配对的贡献。这里还允许只用一个随 $`n`$ 改变的区间。

## 1. 两个基准

用 [753](753-height-rosypipit.md) 的 $`H=\log n`$、$`K\asymp H^2`$、$`Y=n/K`$、$`W=Y/H^2`$。固定平方自由整数 $`M\ge2`$ 和 $`0< \gamma\le1`$。以尖括号表示在

```math
 q\in I=(Y,Y+\gamma W],\quad q\equiv-1\bmod M
```

上的算术平均。任取区间 $`J\subset(\sqrt n,n)`$，令

```math
 h(x)=\frac H{\log x}\ (x\in J),\quad h=0\ \text{于其余处},\quad
 m=\frac1n\int h,\quad
 T_q(r)=H\#\{p\in J:p\text{ 为素数},\ p\equiv r\bmod q\}.
```

置 $`K_q=n/q`$，$`R_q=q/\varphi(q)`$，$`U_q(r)=R_q[(r,q)=1]`$。则一致有

```math
 \boxed{\left\langle\frac{\|T_q-mK_qU_q\|_2^2}{qK_q^2}\right\rangle
 =\frac{Hm}{K}+O_{M,\gamma}\left(\frac{\log H}{H^2}\right).} \qquad (1)
```

以常量为基准则有

```math
 \left\langle\frac{\|T_q-K_q\|_2^2}{qK_q^2}\right\rangle
 =(R-1)m^2+(m-1)^2+\frac{Hm}{K}
 +O_{M,\gamma}\left(\frac{\log H}{H^2}\right),\quad
 R=\prod_{p\nmid M}\left(1+\frac1{p(p-1)}\right). \qquad (2)
```

全段时 $`m=1+O(1/H)`$，由分部积分即得。让 $`M`$ 包含不超过固定 $`P`$ 的所有素数，则 $`R-1\ll 1/P`$，常数绝对。先固定 $`P`$ 再令 $`n`$ 趋于无穷。

## 2. 先定倍数，再选第二枚素数

展开 $`q\|T_q\|^2/n^2`$。相等的两素数给出 $`Hm/K_q+O_A(H^{-A})`$，平均后将 $`K_q`$ 换成 $`K`$ 只花 $`O(H^{-3})`$。其余项按正差 $`y-x=lq`$ 加倍，$`1\le l\le K`$。对固定第一素数 $`x`$，第二素数满足

```math
 y\in J\cap(x+lI),\qquad y\equiv x-l\bmod lM .
```

这里 $`q=(y-x)/l`$ 唯一，仍保留作权。两素数都大于 $`lM`$，故必须有 $`(x-l,M)=1`$，与 $`l`$ 互素已自动满足。先在该进程上对 $`y`$ 用 [Harper 讲义第 11 页的 Siegel–Walfisz 定理](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11)，再换元 $`y=x+lt`$。带 $`H`$ 和 $`q`$ 权的内和给出

```math
 \frac l{\varphi(lM)}\int_I t h(x+lt)\,dt.
```

固定 $`t`$，再对 $`x`$ 按模 $`M`$ 的合格单位类用同一定理。类的比例为 $`\prod_{p\mid M,\,p\nmid l}(p-2)/(p-1)`$。令 $`C(u)=\int h(x)h(x+u)\,dx`$。因分母数为 $`|I|/M+O(1)`$，非对角项平均为

```math
 \frac{2}{|I|n^2}\int_I t\sum_{l\ge1}g(l)C(lt)\,dt+O_{A,M,\gamma}(H^{-A}),
 \qquad g(l)=\frac{lM}{\varphi(lM)}
 \prod_{\substack{p\mid M\\p\nmid l}}\frac{p-2}{p-1}. \qquad (3)
```

这里及下文 $`A>0`$ 可任取。空交集直接作零。所有非空截段的端点至少为 $`\sqrt n`$，故 $`lM\le(\log x)^3`$ 对充分大的 $`n`$ 成立。内层权的上界和变差均为 $`O(Y)`$，外层 $`h(x+lt)`$ 的上界和变差均为 $`O(1)`$。分部求和的两次误差合计至多 $`n^2Y H^{O(1)}\exp(-c\sqrt H)`$ 再除以分母数和 $`n^2`$。开闭端点的单点代价和分母数取整同样可吸收。无需短区间版的素数定理。

## 3. 局部平均与消去

在 $`p\mid M`$ 处，$`g`$ 的局部因子为

```math
 \frac{p(p-2)}{(p-1)^2}+\frac{p}{(p-1)^2}[p\mid l].
```

其平均恰为一，包括 $`p=2`$。在 $`p\nmid M`$ 处为 $`1+[p\mid l]/(p-1)`$。故展开 $`g(l)=\sum_{d\mid l}c_d`$ 后有 $`c_d\ge0`$，$`\sum c_d/d=R`$，$`c_d\le(d/\varphi(d))^2/d`$。后一个平方因子的均值有界，展开乘积后上界为

```math
 \prod_p\left(1+\frac{2p-1}{p(p-1)^2}\right)< \infty.
```

二进分段给出 $`\sum_{d\le u}c_d\ll\log(2u)`$ 和 $`\sum_{d>u}c_d/d\ll1/u`$，故 $`\sum_{l\le u}g(l)=Ru+O(\log(2u))`$，$`u\ge1`$。在非负半轴上 $`C`$ 单调不增，因为固定 $`x\in J`$ 后第二因子只会下降或离开区间。又 $`C(0)\le4n`$，$`\int_0^\infty C=n^2m^2/2`$。于是

```math
 \sum_{l\ge1}g(l)C(lt)=\frac{Rn^2m^2}{2t}+O(n\log H).
```

代入 (3) 给出 $`Rm^2+O_{M,\gamma}((\log H)/H^2)`$。减去常量的交叉项立得 (2)。

最后展开 $`R_q=\sum_{d\mid q}\mu^2(d)/\varphi(d)`$。只留与 $`M`$ 互素的 $`d`$，其整除比例为 $`1/d+O(M/|I|)`$。用刚才相同的系数上界，得 $`\langle R_q\rangle=R+O_{A,M,\gamma}(H^{-A})`$。每个 $`q< n`$ 至多含有一枚大于 $`\sqrt n`$ 的素因子，所以限制到单位类至多漏去 $`H`$ 权。利用 $`\|U_q\|^2=qR_q`$，平方展开的两项合计减去 $`m^2\langle R_q\rangle`$，误差小于任意固定对数负幂，得到 (1)。

**与秩差的关系。** 本原投影作用在 $`U_q`$ 后，范数除以 $`\sqrt q`$ 等于 $`|\mu(q)|/\sqrt{\varphi(q)}`$，由每个本原频率的 Ramanujan 和即得。因而在大部分所选分母上，真表的本原分量相对尺度为 $`O(H^{-1/2})`$。这是范数上界，仍缺 [803 式 (4)](803-height-stepedge.md) 的方向。下一步检验只删去短区间内一小部分素数能否改变所有步的反射方向。

**核验。** 一般结论为纸面推导。Lean 辅助核验换元、局部因子、系数界和方差代数。整数与有理数实验核对 1,024 项局部因子、11,361 项互素类折叠以及 96 组区间内的两种差计数。
