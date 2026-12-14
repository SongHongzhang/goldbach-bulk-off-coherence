# 142 · 用当前位置的素因子清空短窗

2026-12-14 · [题面](../README.md) · [整列逼近](140-common-model.md) · [按类选择](141-class-step.md) · [Lean](../lean/PointStep.lean)

假设 Dirichlet GRH。沿用 [139](139-local-root.md) 的 $`H=\log n,\ B=H^{12},\ Q=Q_n,\ a,U_q`$，写 $`h=\log H`$。对 $`n/H^{10}<x\le n`$，取整除 $`x`$ 且在 $`[H^8,n/H^{24}]`$ 中的最小素数为 $`q(x)`$。若不存在或位置在区间外，置 $`q(x)=1`$。令 $`b(x)=a(x)-U_{q(x)}a(x)`$。则对所有偶数 $`|v-n|\le\sqrt n`$ 一致有

```math
 P_v(b,b)=\frac1n\sum_x b(x)b(v-x)
 =\frac{R_w(v)}n+O(h^{9/2}/H).\qquad (1)
```

每个步长单独看都满足 139 的条件。与 141 相比，右侧增加了整个 $`M(v)/n`$，精确到趋零的误差。沿[素数连乘积](129-arc-peak.md)，中心减移位平均就多了 $`(3-2\log 2)h+O(1)`$。所以不能把 141 的结论推广到任意逐点选择。

## 1. 只在剩下的位置做一次整列逼近

记 $`E=\{x\in[1,n]:q(x)=1\}`$，并写

```math
 V(x)=\mathbf1_{[1,n]}(x)
 \sum_{d\le Q}s_d\frac{\mu(d)c_d(x)}{\varphi(d)},\qquad
 s_d=1-\sqrt{1-T_0(Q/d)}.
```

若 $`q=q(x)>1`$，则 $`k=x/q>H^{14}`$。对每个 $`|r|\le B`$，数 $`x-qr=q(k-r)`$ 是正合数，故短窗和与 $`a(x)`$ 都为零。其余位置只用步长 1。由 140 式 (1)，包括区间外的尾部在内，有

```math
 b=a-\mathbf1_E V+e,\qquad
 \|e\|^2=\frac1n\sum_x |e(x)|^2\ll H^{-6}.
```

完整周期下，$`V`$ 的区间内公式有平方均值 $`\sum_{d\le Q}\mu^2(d)s_d^2/\varphi(d)\ll h`$，用 Ramanujan 和正交性和 [129 第 1 节](129-arc-peak.md)。在区间中逐对展开，每项模长至多 1，周期至多 $`Q^2`$，故均值只差 $`O(Q^4/n)`$。由 $`\|a\|^2\ll H`$，配对中去掉 $`e`$ 的损失为 $`O(H^{-5/2})`$。

## 2. 两个禁类足以同时处理两种误差

令 $`z=\exp(H/(1000h))`$。对每个 $`H^8\le p\le z`$ 且 $`p\nmid v`$ 的素数，禁止 $`x\equiv0,v\bmod p`$。以 $`D_v`$ 表示 $`[1,n]`$ 中通过全部筛选的整数。对 $`W=1,V^2`$ 有

```math
 \frac1n\sum_{x\in D_v} W(x)
 \ll \left(\frac{h^2}H\right)^2
 \begin{cases}1& W=1,\\ h& W=V^2.\end{cases}\qquad (2)
```

对非负权直接用 [011 第 3 节](011-square.md) 的偶阶容斥，截到 $`K=2\lceil30h\rceil`$。若命中 $`m\ge1`$ 个坏事件，截断交错和为 $`\binom{m-1}K\ge0`$。对每个选出的素数集合，每个素数有两个禁类可选。固定选法后，展开 $`V^2`$ 中一对分母 $`d,e`$，它们的最小公倍数与筛模互素。因此完整周期的主项等于原均值乘各禁类的密度。沿所选余类计数，余段至多有 $`Q^2`$ 项。全部取整误差除以 $`n`$ 后至多

```math
 O\big(Q^4(2z)^{K+1}/n\big)=O(n^{-9/10}).
```

用 [Mertens 估计](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，所筛素数的 $`\sum 2/p\le 3h`$。主项补回完整乘积的代价至多是原均值乘 $`\sum_{j>K}(3h)^j/j!\ll H^{-20}`$，这里用 $`j!\ge(j/e)^j`$。乘积满足

```math
 \prod_{\substack{H^8\le p\le z\\p\nmid v}}(1-2/p)
 \le (1+O(H^{-7}))\prod_{H^8\le p\le z}(1-1/p)^2
 \ll \left(\frac{h}{\log z}\right)^2 .
```

被略去的素数至多 $`O(H)`$ 个。这证明了 (2)。同样可把选步长的上限缩短到 $`z`$，也可在范围中任取一个可用素因子。

## 3. 交叉项与两端同时改动

在 $`P_v(\mathbf1_E V,a)`$ 中，若 $`x>n/H^{10}`$ 且有贡献，则 $`x`$ 通过上述筛选，因为 $`v-x`$ 是大于 $`n^{1/3}>z`$ 的素数。对小位置用 $`|V|\le Q`$，其余位置用 (2) 与 Cauchy，得到

```math
 |P_v(\mathbf1_E V,a)|
 \ll QH^{-9}+H\left(\frac{h^2}H\right)^2\sqrt h
 \ll h^{9/2}/H .
```

在 $`P_v(\mathbf1_E V,\mathbf1_E V)`$ 中，任一端过小的部分至多 $`2Q^2H^{-10}`$。余下两端都通过同一双禁类筛，用 $`2|uv|\le u^2+v^2`$，总计 $`O(h^5/H^2)`$。展开双线性式即得 (1)。

更一般地，可在任意指定位置保留步长 1，只在其余位置按上法切换。若保留位置的指标为 $`I`$，所得列在配对中可换成 $`a-IV`$，两端可以另选指标。新增误差要估计 $`P_v(\mathbf1_E |V|,|V|)`$。只禁 0，照 (2) 对 $`V(x)^2,V(v-x)^2`$ 使用单禁类筛，乘积改为 $`O(h^2/H)`$，第二个权限制在 $`1\le v-x\le n`$。故新增误差为 $`O(h^3/H)`$，仍在 (1) 的范围内。

[PointStep.lean](../lean/PointStep.lean) 按 [009](009-marks.md) 的环境严格核验。BOC.PointStep.composite、vanish 证明合数窗口及其消失，upper 证明偶阶容斥上界，loss、both 核验交叉项不等式与双线性展开。只用标准三公理。筛的渐近估计及 (1) 是纸面结果。原题尚未证明。下一步检验只删去一个符号的代价。
