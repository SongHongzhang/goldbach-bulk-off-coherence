# 747 · 逐行调节两个间隔，平方筛把总费用降到必要量级

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightBuffPipit.lean)

将 [746](746-height-plainpipit.md) 的右端因子沿二倍轨道相乘。有限处需要压过中心减移位，实处则相反。下面分别给出逐中心的必要下界和可以独立计算的充分间隔。所有一般估计为纸面。

## 1. 正部误差与必要费用

沿用 [744](744-height-meadowpipit.md) 的 $`m,R,W,c_x,s_x,C,D`$，取 $`T=\lceil H^4\rceil`$。746 的 $`J(z)`$ 换成

```math
 \prod_{i=0}^{T-1}J(z^{2^i}).
```

在二处赋值为 $`T[z=1]`$，每个复嵌入的对数模除以 $`T`$ 为 $`[z=1]+O(H/T)`$，由 [737](737-height-piedcrow.md) 的首尾公式。左端 $`I(A_x)`$ 保持一次。

取非负数 $`a_x,b_x`$，这次都已包含行重数。取 $`M_x=\lfloor Ta_x\rfloor+1>T(c_x-s_x)`$，令 $`j_x=\lceil(M_x+Tb_x)/\log_2 3\rceil`$。仍按 746 乘成 $`Z`$，置 $`\mathcal H_T=\log_2|\mathrm{Norm}(Z)|/(gT)`$。由正交性，合数左端在实处取两个对数的大者只花每行 $`O(1/T)`$，$`I`$ 本身花 $`O(H/T)`$。因 $`\sum W=O(RnH^2)`$，得到

```math
 \begin{aligned}
 \nu_2(Z)/T&=C-D+\sum p_xa_x+o(Rn),\\ \mathcal H_T&=C-D+\sum a_x+\sum(1-p_x)b_x\\ &\quad+\sum_{p_x=0}(s_x-c_x-b_x)_++o(Rn).
 \end{aligned} \qquad (1)
```

要令最后的正部和为 $`o(Rn)`$，两个间隔分别必须满足

```math
 \sum a_x\ge(1-o(1))RnH,\qquad \sum b_x\ge(1-o(1))RnH .
```

确实，$`\sum c_x,\sum s_x\sim RnH`$ 分别由素数定理按步求和。两者交叠 $`\sum\min(c_x,s_x)`$ 只需数 $`y,y+s`$ 同素，乘权后为 $`O(Rn)`$，见 [738 第 4 节](738-height-palmcrow.md)。又 $`\sum p_x s_x=O(Rn)`$ 由二点筛和 [004](004-truncation.md) 的移位平均。故将 $`(c_x-s_x)_+`$ 在全段求和、$`(s_x-c_x)_+`$ 在合数左端求和都有上述首项。取整只影响 $`O(X/T)`$。

## 2. 只用短除数

取 $`Q=X^{1/4}\exp(-\sqrt H)`$，下文 $`d,r`$ 限奇平方自由数。写

```math
 G=\sum_{r\le Q}1/\varphi(r),\qquad
 L(u)=\frac1G\sum_{r\le Q}\prod_{p\mid r}\frac{1-p[p\mid u]}{p-1}
 =\sum_{d\mid u,\ d\le Q}\lambda_d,\qquad
 B(u)=L(u)^2+[u\le Q].
```

有 $`\lambda_1=1,|\lambda_d|\le1`$，由 [733 第 2 节](733-height-jackdaw.md) 取 $`g(p)=1/p`$。奇素数指示被 $`B`$ 支配，且 $`\sum_{d,e}\lambda_d\lambda_e/[d,e]=1/G`$，此处方括号表示最小公倍数。取

```math
 a_x=W B(y),\qquad b_x=w\sum_s B(y+s).
```

两者分别支配 $`c_x,s_x`$，故 (1) 可用且正部恒为零。定义

```math
 I_n=\frac1n\int_0^n\log t\log(n-t)\,dt,\qquad
 K(v)=\sum_{\substack{d,e\le Q\\([d,e],v)=1}}
 \frac{\lambda_d\lambda_e}{\varphi([d,e])}.
```

则一致有

```math
 \begin{aligned}
 \frac{\sum a_x}{Rn},\ \frac{\sum b_x}{Rn}
 &=I_n/(2G)+o(1)\sim4H,\\ \frac{\sum p_xa_x}{Rn}&=(\log n-1)K(n)+o(1),\\ \frac{\sum p_xb_x}{Rn}&=(\log n-1)\mathbb A_s K(n+s)+o(1).
 \end{aligned} \qquad (2)
```

第一行表示两者分别满足同一个式子。这里 $`G=\frac12\log Q+O(1)`$。将奇平方自由上的 $`1/\varphi`$ 写成奇数调和权与乘性函数的卷积，后者在奇素数一次、二次幂上为 $`1/(p(p-1)),-1/(p(p-1))`$，更高幂为零。总和一，绝对对数矩有限，即得。

## 3. 余项与端点

逐步展开平方。全体奇数上每个模数 $`l=[d,e]`$ 的倍数密度为 $`1/(2l)`$，区间计数误差常数级，分部求和后所有项合计 $`O(Q^2H^2)=o(X)`$。由于 $`B(u)\ll X^{o(1)}`$，删补长度 $`O(\sqrt X+Q)`$ 的端点及小数修正，取整和恢复移位的对数都可略。具体地 $`\sum_y|\log(y+s)-\log y|\ll |s|H`$，乘回另一端对数即可。主项积分上限从 $`n+s`$ 换回 $`n`$ 的误差亦可略，系数绝对和至多对数幂，因为每个 $`l`$ 至多 $`3^{\omega(l)}`$ 对。第一式成立。

素数左端时令 $`v=n`$ 或 $`n+s`$，$`x\equiv v\bmod l`$。若 $`(l,v)>1`$，素数 $`x`$ 必整除 $`v`$，全删这些左端只损失 $`X^{o(1)}`$，即使在展开中取绝对值也由除数界成立。对单位类，用 [Bombieri–Vinogradov 定理 20.2](https://websites.umich.edu/hlm/math775/ch20.pdf#page=6)。对 $`l\le Q^2`$，记 $`E_l`$ 为素数对数权相对 $`u/\varphi(l)`$ 在所有单位类和 $`u\le3X`$ 的最大绝对误差。模数上限比半次幂少任意固定次对数，故 $`\sum E_l\ll XH^{-40}`$，剔除素数幂的代价 $`O(Q^2\sqrt X H^2)`$ 也足够小。由平凡计数 $`E_l\ll XH/l`$，因此

```math
 \left(\sum_{l\le Q^2}3^{\omega(l)}E_l\right)^2
 \ll XH^{-40}\cdot XH\sum_{l\le Q^2}9^{\omega(l)}/l\ll X^2H^{-30}.
```

末步用欧拉乘积。用 $`\log(v-x)`$ 分部求和只多花 $`O(H)`$。主项积分为 $`v(\log v-1)`$，端点同上，得 (2)。同理素数定理给 $`C/(Rn)=\log n-1+o(1)`$。

于是 $`\mathcal H_T/(Rn)`$ 扣除

```math
 (\log n-1)+I_n/G-(\log n-1)\mathbb A_s K(n+s)
```

后为 $`-D/(Rn)+o(1)`$。加上 $`M_n/n`$ 后逐中心的独立上界仍缺。下步求 $`K(v)`$ 的首项，并检验两个间隔的常数四是否由本次平方筛本身强制。

Lean 核分离、最大值误差、必要费用和单素数二阶矩等。用有理数核 43 个截点的二次型及 4,257 个奇数上界。
