# 625 · 用真实余因子作指数，一个尺度的残量有逐中心渐近

2026-12-17 · [题面](../README.md) · [Lean](../lean/HeightYellowhammer.lean)

沿用 [624](624-height-longclaw.md) 的 $`A,I_p,d,\Omega`$，只保留一份反射。令 $`\sigma=0.0015,\ Z=X^\sigma,\ T=X^{0.513}`$。在右端只保留

```math
 \mathcal Y=\{y=uq\le3X:q>T\text{ 为素数},\ R_Z(u)=1\}.
```

分解唯一，允许 $`u=1`$。令 $`L=\lceil H^4\rceil,\ M=XL`$，取矩阵

```math
 T_v(x,y)=[x+y=v]A(x)D(y),\quad
 D(uq)=(\Omega^{1/M})^{\lfloor L\log_X u\rfloor},\qquad
 D(y)=0\quad(y\notin\mathcal Y).
```

无穷处每个非零右系数的对数模一致有界。所有素处用同一尺度 $`\lambda=\tau X/H`$。记 $`E_p`$ 为局部值指数，定义

```math
 Q_v(\tau)=H\sum_{Y< p\le3X}(\log p)
 \frac{\sum_y|D(y)|_p^\lambda-E_p}{1-p^{-\lambda}}.
```

令 $`B=F+G`$ 如 [575](575-height-auklet.md)，$`P_1(q)=H`$ 在素数 $`q>T`$ 上成立，其他为零。

**纸面定理。** 对每个实际偶数和 $`v`$ 及 $`\tau\asymp h=1+\log H`$ 一致有

```math
 \boxed{\frac{Q_v(\tau)-(B*P_1)(v)}v
 =(1+o(1))\,\mathfrak S(v)HV
 \frac{2e^{-\tau\sigma/2}}{\sigma^2(1-\sigma)\tau^2}.} \qquad (1)
```

等式左端非负。取有界实数 $`s`$ 并置

```math
 \tau_v=\frac4{3\sigma}\log H+\frac2\sigma\log\mathfrak S(v)+s,
```

则

```math
 \boxed{\frac{Q_v(\tau_v)-(B*P)(v)}v
 =\frac{9e^{-\gamma}}{8(1-\sigma)}e^{-\sigma s/2}+o(1).} \qquad (2)
```

这次没有假定该中心真实配对同阶。尺度增长很快，单一尺度指同一反射的全部素处共用它。

## 1. 把余因子一单独取出

去掉零列和对应的零行后用 624 的直和计算。记 $`a_p=\log_X p,\ b_u=\log_X u`$。直接得到

```math
 Q_v=H\sum_{p}(\log p)\sum_{uq\in\mathcal Y}
 I_p(v-uq)\exp\left(-\tau a_p\lfloor Lb_u\rfloor/L\right).
```

反射的非零项没有绕回。$`u=1`$ 恰给 $`B*P_1`$。其余项可去掉取整，统一相对误差 $`O(\tau/L)`$。对这些正项，只需保留矩形

```math
 Y< p\le T,\qquad Z< u\le X^{0.0017}.
```

事实上，未加指数的全部项至多 $`O(v\mathfrak S(v)HV)`$。先用 $`B(x)\le H_0 R(x)`$，再固定 $`u`$，按 [586 第 3 节](586-height-tropicbird.md) 对 $`R(v-uq)`$ 求和。$`q>T`$，故去掉 $`\log q`$ 只需除以 $`\log T`$。而 $`\sum_{u\le3X/T} R_Z(u)/u\ll1`$ 由 Mertens 乘积得出。矩形外若 $`p>T`$，则 $`a_p b_u\ge\sigma/2+0.0000195`$。若 $`u>X^{0.0017}`$，则 $`a_p\ge1/2-U/H`$，亦有同样余量。故外部相对 (1) 至多 $`O(\tau^2e^{-0.0000195\tau})=o(1)`$。

## 2. 矩形上按行换成密度

此时 $`u=r`$ 必为素数，因为 $`2\sigma>0.0017`$。对任意子矩形，在和上作替换

```math
 I_p(v-rq)\ \longrightarrow\ R(v-rq)/p .
```

含 $`H\log p`$ 的累计误差可为 $`O_A(XH^{-A})`$，任取固定 $`A`$。具体核对如下。

- $`v-rq=p`$ 的短端总共至多 $`O(TH^2)`$，因 $`rq`$ 分解唯一。若 $`r\mid v`$，按其倍数删去，实际项及平均项共 $`O(XH^{O(1)}/Z)`$。若 $`p\mid v`$，命中要求 $`p\mid rq`$，与 $`r< p< q`$ 矛盾，平均项也可略。
- 用 [585](585-height-moorhen.md) 的长变量 $`q`$、短变量 $`r`$。短变量上界略有扩大，但仍有 $`2r< p`$，长盒远大于 $`pX^{o(1)}`$，对角与互素条件不变。第 4 节两指数在 $`a\le0.513,\ b\le0.0017`$ 时分别至多 $`-0.00049`$ 与小于 $`-0.03`$。删 $`rq< XH^{-A-10}`$ 后按 586 第 2 节分离区间，长权取素数指示。子矩形只额外限制两组系数的支撑。最后对 $`e^{-\tau ab}`$ 作二维分部求和，代价至多 $`O((1+\tau)^2)`$，预留对数幂即可。

由 586 第 3 节及分部求和，固定 $`r`$ 的剩余计数为

```math
 \sum_{T< q< v/r,\ q\text{ prime}}R(v-rq)
 =(1+o(1))\frac{vV\mathfrak S(v)}{r H(1-b_r)} .
```

也可先删 $`rq< v/H^{10}`$，再以 $`\log q=(1-b_r)H+O(h)`$ 去权。这里 $`V`$ 随尺度变化，删端误差仍是相对小量。

## 3. 两个边界的贡献

代回后，除以 $`v\mathfrak S(v)HV`$，主项为

```math
 \int_{1/2}^{0.513}\int_\sigma^{0.0017}
 e^{-\tau ab}\frac{db\,da}{b(1-b)}.
```

确实，两个素数和的测度分别是 $`(\log p)/(Hp)`$ 与 $`1/r`$，由素数定理任意固定对数节省和分部求和可换成 $`da,db/b`$。因 $`\tau\asymp h`$，主积分只按对数幂衰减，故可取足够精度。将下端 $`1/2-U/H`$ 改为 $`1/2`$ 的相对代价为 $`O(\tau U/H)=o(1)`$，由先对 $`a`$ 积分得到。

令 $`a=1/2+x/\tau,\ b=\sigma+y/\tau`$。抽出 $`e^{-\tau\sigma/2}/\tau^2`$ 后，指数部分为 $`e^{-\sigma x-y/2-xy/\tau}`$。由支配收敛，剩余积分趋向 $`2/(\sigma^2(1-\sigma))`$，即 (1)。

最后 $`HV\sim e^{-\gamma}H^{2/3}h^2`$，且 $`\mathfrak S(v)\ll h`$ 并有绝对正下界。代入 $`\tau_v`$，再按 575 第 3 节换回 $`P`$，其中 $`q\le T`$ 费用为 $`O(TH^2)`$，其余换权误差为 $`o(X)`$。这证明 (2)。

**有向差。** (2) 的主项乘 $`v`$ 后是线性函数，中心减对称移位时自动消失。按 575 式 (2)，仍需控制读数本身相对参照的上偏差。下一步让全部和数也共用一个尺度，检验不依赖逐中心调参的扣除公式。不能把 (1) 的相对误差直接当作归一后的一致小量。

Lean 核矩形指数、唯一性、边界换元、临界参数与常数。色散延伸、分部求和、局部公式与极限为纸面证明。
