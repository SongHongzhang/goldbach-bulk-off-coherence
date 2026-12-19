# 808 · 一张筛余表同时影响固定比例的步和分母

2026-12-19 · [题面](../README.md) · [Lean](../lean/HeightMirrorBand.lean)

[807](807-height-mirrorsign.md) 中，单步构造可以依赖分母和步。现在只用一张表，将四个频率同时放进许多大分母的本原空间。代价是先限定步指数的同余类，以及放弃对一般合数分母逐个构块参数的要求。

## 1. 结论与范围

沿用 [753](753-height-rosypipit.md) 的窗口 $`Y< q\le Y+W`$，其中 $`H=\log n`$，$`Y\asymp n/H^2`$，$`W=Y/H^2`$。取所有 $`1\le i< L`$ 且 $`i\equiv1\bmod 11`$ 的正步 $`s=2^i`$。对每个充分大的偶数 $`n`$，存在一张零一表 $`a`$，支撑在 $`(\sqrt n,n)`$ 中无不超过 $`z=\exp(\sqrt H)`$ 的素因子的整数上，且 $`\sum a_x\sim n/H`$。

令 $`X_t=u^T R_t u`$ 为 [797](797-height-digitmirror.md) 中固定分母、步和中心的有向秩差。存在绝对常数 $`c>0`$ 和同一批 $`\gg W`$ 个分母，使上述所有步及两个中心 $`t=n\pm s`$ 同时满足

```math
 \boxed{\mathbb E_{d,\rm threshold} X_t\le-\frac{c q}{4^{\omega(q)}H^2}.} \qquad (1)
```

其中有 $`\gg W/H`$ 个素数分母，对它们还有更强结论

```math
 \boxed{\mathbb E_{\rm threshold} X_t\le-cq/H^2\qquad\text{对每个构块参数 }d.} \qquad (2)
```

两式可换为 [798](798-height-blindlist.md) 第二阶段的确定性阈值平均，常数可缩小。**没有替换第一阶段的几何平均。** 本文不要求 [755](755-height-berthelot.md) 的全部短模前缀分布，也不要求表在每处符合素性。两式均未合计其他步和分母。

## 2. 先控制筛余权的折叠方差

用 755 的 $`V,w_x`$，令 $`T_q(r)=\sum_{x\equiv r\bmod q}w_x`$，$`K_q=n/q`$。对整个窗口有

```math
 \frac1{qK_q^2}\sum_r(T_q(r)-K_q)^2
 =R_q-1+O(\sqrt H/K_q)+o(1),\qquad
 R_q=\prod_{\substack{p\le z\\p\mid q}}(1-1/p)^{-1}. \qquad (3)
```

确实，将平方和按差 $`lq`$ 展开。用 755 第 2 节的相邻阶容斥，每个 $`|l|\le K_q`$ 的和为 $`(n-|l|q)S(lq)+O_A(nH^{-A})`$，其中

```math
 S(lq)=R_q\prod_{\substack{p\le z\\p\nmid q}}
 \left(\frac{p(p-2)}{(p-1)^2}+\frac{p}{(p-1)^2}[p\mid l]\right).
```

两禁类的计数在每个区间上取整误差一致，端部损失 $`O(\sqrt n/V^2)`$ 可吸收。零差也包含在内。去掉 $`R_q`$ 后乘积展开为 $`\sum_{d\mid l}c_d`$，系数非负，且 $`\sum c_d/d=1`$，$`R_q\sum c_d=V^{-1}\ll\sqrt H`$。三角权 $`(1-|l|/K_q)_+`$ 在 $`d`$ 的倍数上求和为 $`K_q/d+O(1)`$，由两侧单调性得到。再用 $`\sum w_x=n+O_A(nH^{-A})`$ 即得 (3)。

## 3. 频率、分母和一张表

固定 $`D=2^{11}-1`$，$`\alpha=(1+1/Y)/D`$。记 $`\epsilon=10^{-4}`$，$`\beta_j=1-j/5`$，定义周期函数

```math
 F(u)=1+\epsilon\sum_{j=1}^4
 \frac{\sqrt{\beta_j}\cos(2\pi ju)}{2\sin(2\pi j/D)} .
```

有 $`1/2\le F\le3/2`$。令各位置独立取一，概率为 $`w_x F(\alpha(x-n/2))/H`$，因 $`V^{-1}\ll\sqrt H`$ 最终合法。总期望为 $`(1+o(1))n/H`$。为看出这一点，按模 $`D`$ 的单位类用 755 的单端前缀估计。每个非常数频率只剩相位 $`j x/(DY)`$ 随位置变化。对应积分为 $`O_D(Y)`$，分部求和只放大前缀误差 $`O_D(1+n/Y)`$ 倍。总计数由方差界集中。

取充分小的固定 $`\eta,\gamma>0`$。只保留

```math
 Y< q\le Y+\gamma W,\quad q\equiv-1\bmod D,\quad
 (q,6)=1,\quad R_q\le1+\eta^2,\quad 4^{\omega(q)}\le H^5 .
```

这样的分母有 $`\gg W`$ 个。先令 $`q`$ 在模 $`D`$ 与所有不超过固定大数 $`P`$ 的素数的最小公倍数下余负一。在该固定进程中，$`\sum_{p\mid q,p>P}1/p`$ 的平均至多 $`\sum_{m>P}1/m^2+o(1)`$，逐项计数的取整总误差至多 $`O(\log Y)`$ 再除以进程长度。取 $`P`$ 充分大即可。最后一项由 [801 第 4 节](801-height-steppair.md) 的窄窗四重除数和排除 $`O(W/H^2)`$ 个。对素数只须原进程模 $`D`$。由 [Harper 讲义第 11 页的 Siegel–Walfisz 估计](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11)，两端作差给 $`(1+o(1))\gamma W/(\varphi(D)\log Y)`$，因为固定模数的指数误差是 $`o(W/H)`$。

令 $`k=(q+1)/D`$，与 $`q`$ 互素。关键是

```math
 n|\alpha-k/q|=\frac{n(q-Y)}{DqY}\ll\gamma,\qquad
 s\equiv2\bmod 2D,\qquad \frac{ks}{q}=\frac{s}{D}+\frac{s}{Dq}.
```

第一式让所有位置都近似同一个模 $`q`$ 的波。第三式最后一项一致趋零，且第二式连半步差的符号也保留。

写 $`B_q`$ 为实际折叠计数，$`v_q=K_q/H`$。同一张表可以同时满足

```math
 \left\|B_q-v_q F(k(\,\cdot-n/2)/q)\right\|_2
 \le (C(\eta+\gamma)+o(1))v_q\sqrt q . \qquad (4)
```

先看均值，误差由 $`H^{-1}(\|F\|_\infty\|T_q-K_q\|_2+O(\gamma)\|T_q\|_2)`$ 控制，用 (3) 即可。再看波动。固定 $`q`$ 时，各类计数独立，中心化平方之和期望至多 $`O(n/H)`$，每项至多 $`O(H^4)`$。用有界差分，超过期望 $`nH^{-1/2}`$ 的概率至多 $`\exp(-c'n^2/(qH^9))`$。对所有分母取并仍趋零。因 $`qv_q^2\asymp n`$，得到 (4)。

## 4. 恢复两种有向估计

令 $`f`$ 为折叠步差。由 (4) 及半步相位，它在二范数下距

```math
 f_0(r)=-v_q\epsilon\sum_{j=1}^4\sqrt{\beta_j}
 \sin(2\pi jk(r-n/2)/q)
```

至多 $`(2C(\eta+\gamma)+o(1))v_q\sqrt q`$。先取 $`\eta,\gamma`$ 足够小再取 $`n`$ 足够大，可将此界压到 $`10^{-3}\epsilon v_q\sqrt q`$。正交投影不放大该误差，反射保范。因 $`\|f_0\|\le4\epsilon v_q\sqrt q`$，相应二次项的误差小于 $`0.01\epsilon^2 v_q^2q`$。

在素数分母上，807 第 2 节对任意 $`d`$ 给出主项至多 $`-0.06\epsilon^2 v_q^2q`$，因为步角趋于 $`4\pi/D`$。乘回 $`(q/(600n))^2`$ 后，至多一的正同块修正可吸收。这证明 (2)。

对一般保留分母，四个频率均为本原频率，因为 $`(q,6)=1`$。直接用正弦正交，

```math
 f_0^T R_t f_0=-\tfrac12\epsilon^2v_q^2 q
 \sum_{j=1}^4\beta_j\cos(2\pi jks/q)\le-0.9\epsilon^2v_q^2 q .
```

由 797 第 3 节，构块平均后使用本原投影的二次项乘 $`4^{-\omega(q)}`$，因为这里只取奇分母。同块修正绝对值期望至多 $`2^{1+\omega(q)}`$。乘回尺度后得到 (1)，且 $`O(qH^{-10})`$ 的阈值清单误差也比 $`q/H^7`$ 小。

**边界与核验。** 这是纸面构造。固定比例不等于全部步，未反驳 807 的连续步估计。选取的相位也可能改变短模前缀分布。Lean 辅助核验频率差、步周期、局部乘积、折叠方差与恢复尺度。实验核 495 个折叠平方和、5,940 个局部乘积与 10,350 个合成相位读数。下一步检验若要求输入仅在实际素数上非零，折叠方差还能否在固定比例的分母上足够小。
