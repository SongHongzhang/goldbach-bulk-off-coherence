# 029 · 指定素因子与两个标记的位置

2026-12-14 · [题面](../README.md) · [前一篇](028-divisor-test.md) · [Lean](../lean/MarkDensity.lean)

[028](028-divisor-test.md) 在整数中加入短除数条件。这里计算 [027](027-marked-series.md) 的连续模型对这种检验的反应，并找出模型内的精确分界。另一个结果是两个标记位置的联合密度。截点区间越窄，这个**带符号**的密度就越需要大幅抵消。

## 1. 记号与结论

沿用 027。两侧正坐标各自和为 1，$`k`$ 层的测度为 $`d\nu_k=(\prod_{i<k}dv_i)/(k!\prod_{i\le k}v_i)`$。令 $`\nu=\sum_k\nu_k`$，联合测度是

```math
dM_\theta=(1+\theta(-1)^{k+k'})\,d\nu\,d\nu',\qquad -1\le\theta\le1.
```

记 $`\kappa`$ 的光滑概率密度为 $`\rho`$，支撑在 $`[\kappa_0,\kappa_1]`$，$`\alpha,\beta>0,\ \alpha+\beta<\kappa_0<\kappa_1<1`$。写 $`F(w)=\Pr(\kappa\ge w)`$，$`f(u,v)=F(2-u-v)`$。每一对标记坐标 $`p>\alpha,q>\beta`$ 的贡献 $`K_{p,q}`$ 是 $`pq`$ 乘以在未标记坐标上对 $`f`$ 作的差分，$`u,v`$ 记录未收入除数的坐标和。总权 $`K=\sum K_{p,q}`$。

考虑从两侧各指定一个坐标子集，允许某一侧空，记其坐标和为 $`c,d`$。给指定子集任意有界可测的对称权 $`W`$，只依赖被指定的两列坐标。若 $`W`$ 在两侧同时为空时为零，且只在

```math
c+d<\kappa_0-\alpha-\beta
\qquad (1)
```

内有支撑，则

```math
\boxed{\int K\sum_{S,T}W(v_S,v'_T)\,dM_\theta=0.}
\qquad (2)
```

这里 $`v_S`$ 表示所选坐标列，$`S,T`$ 分别遍历两侧的全部子集。这个消失范围覆盖 028 所得的短除数范围，模型甚至允许两侧的检验系数耦合。它只检验由对数坐标表示的主项，不检验具体素数的剩余类或误差的对数节省。

若 $`\kappa_0`$ 是支撑的实际下确界，(1) 不能统一扩大。仅在左侧指定一个坐标就能检测到 $`\theta`$。精确公式见第 3 节。

## 2. 一个坐标能否兼作标记

设左侧已指定 $`r`$ 个坐标 $`t_1,\ldots,t_r`$，总和 $`c<1`$。对其余坐标积分，按 $`\sigma^k`$ 加权，$`\sigma=1`$ 或 $`-1`$。指定部分的测度为

```math
\frac1{r!}\prod_{i=1}^r\frac{dt_i}{t_i}.
```

这是把指定坐标从 $`k`$ 个坐标中选出，二项式系数与 $`1/k!`$ 相乘的结果。记 $`A=1-\alpha`$，$`\Delta_S=\prod_{i\in S}(1-T_{t_i})`$，$`T_t g(u)=g(u+t)`$。用 027 的单纯形算子 $`D_{L,\sigma}`$，令 $`S=\{1,\ldots,r\}`$。要作用在左自变量上的算子是

```math
\begin{aligned}
P_\sigma g
={}&\mathbf1_{c< A}\,\sigma^{r+1} D_{A-c,\sigma}(\Delta_S g)\\[3pt]
&+\sigma^r\sum_{\substack{i\in S\\t_i>\alpha}}
 t_i\left.\frac{\partial}{\partial L}
 D_{L,\sigma}(\Delta_{S\setminus\{i\}}g)\right|_{L=1-c}.
\end{aligned}
\qquad (3)
```

第一行只在 $`c< A`$ 时使用。标记在指定坐标以外时，将它作为单纯形的依赖坐标。它的权消去分母，余下自由坐标总和小于 $`A-c`$。标记在指定坐标以内时，它不再参加差分。此时所有自由坐标的和必须**恰好**为 $`1-c`$。对积分上限求导给出这个积分，最后一个坐标的雅可比为 1。没有自由坐标的层只落在 $`c=1`$ 上，不属于 (1)。

对指数测试 $`e^{i\lambda u}`$，每个自由坐标的差分除以坐标后至多为 $`\min(|\lambda|,2/t)`$。在对上限求导的项里，先用 $`|\lambda|`$ 控制最后一个坐标，其他坐标按 027 第 1 节作立方体放宽。求导后的绝对级数至多多一个 $`|\lambda|`$ 因子，因此允许逐项求导和傅里叶反演。对指定子集数目的求和也绝对收敛，因 $`2^{k+k'}`$ 可被 027 的绝对级数吸收。

现在用

```math
D_{L,1}g=g(0)-Lg'(0),\qquad D_{L,-1}g=g(L)
```

及其关于 $`L`$ 的导数。左右各按 (3) 处理，右侧把 $`A`$ 换为 $`B=1-\beta`$。

- $`\sigma=1`$ 时，两端只读出 $`0\le u\le c,\ 0\le v\le d`$ 处的函数值和导数。(1) 下 $`2-u-v>1`$，函数在附近恒为零。
- $`\sigma=-1`$ 时，所有读出点都满足 $`u\ge A-c,\ v\ge B-d`$。因而 $`2-u-v\le\alpha+\beta+c+d<\kappa_0`$，函数在附近恒为 1。若任一标记在指定集合内，导数为零。否则至少有一道非空差分，常数被消去。

这证明 (2)。

## 3. 单个指定坐标的精确密度

令 $`\psi`$ 为 $`(0,1)`$ 上有界可测函数，端点延拓取零。只在左侧指定一个坐标 $`t`$。此时不用 (1)。第二端没有指定坐标，故 $`\sigma=1`$ 的部分依然为零，因为 $`v=0`$ 附近 $`f`$ 对所有 $`0\le u\le1`$ 为零。$`\sigma=-1`$ 的第二端给出 $`-f(u,B)=-F(1+\beta-u)`$。代入 (3) 得

```math
\boxed{\begin{aligned}
\int K\sum_i\psi(v_i)\,dM_\theta
&=\theta\int_0^1\psi(t)J(t)\frac{dt}t,\\[3pt]
J(t)&=\mathbf1_{t< A}\big(1-F(\alpha+\beta+t)\big)
  +\mathbf1_{t>\alpha}\,t\rho(t+\beta).
\end{aligned}}
\qquad (4)
```

第一项来自标记在指定坐标外，第二项来自兼作标记。两项都非负。第一层的原子 $`t=1`$ 不贡献，因为 $`K`$ 在该层为零。若 $`\kappa_0`$ 是支撑下确界，$`\kappa_0-\alpha-\beta<t< A`$ 时第一项为正，证明了分界的最优性。这里用 $`\kappa_0<1`$ 保证区间非空。

取 $`\psi(t)=t`$ 可复核归一化。两项对 $`dt`$ 的积分分别为 $`1+\beta-\mathbb E\kappa`$ 和 $`\mathbb E\kappa-\beta`$，相加等于 1。

## 4. 只记录标记的位置

另一种检验只在选定一对标记后给它们加权。对任意有界可测函数 $`\Phi`$，有

```math
\boxed{
\int\sum_{p,q}\Phi(p,q) K_{p,q}\,dM_\theta
=\theta\int_\alpha^1\int_\beta^1
 \Phi(p,q) F''(p+q)\,dq\,dp .
}
\qquad (5)
```

事实上此时只留 (3) 的第二行，每边一个指定坐标。两侧标记各自消去测度分母。无奇偶符号的部分只读 $`f_{uv}(0,0)=0`$。带奇偶符号的部分给出 $`f_{uv}(1-p,1-q)=F''(p+q)`$。端点原子依旧不贡献。

积分掉 $`q`$ 给出 $`-F'(p+\beta)=\rho(p+\beta)`$。再次积分得到总质量 $`\theta`$。然而取绝对值后，抵消的代价很大。取 $`\Phi`$ 为密度的符号，利用 $`F''`$ 的支撑及每条 $`p+q=s`$ 上允许的 $`p`$ 区间长度，有

```math
\begin{aligned}
\int\sum_{p,q}|K_{p,q}|\,dM_\theta
&\ge |\theta|\int_{\kappa_0}^{\kappa_1}(s-\alpha-\beta)|F''(s)|\,ds\\[3pt]
&\ge \frac{2|\theta|(\kappa_0-\alpha-\beta)}{\kappa_1-\kappa_0}.
\end{aligned}
\qquad (6)
```

最后一步中，$`F`$ 从 1 降至 0，由中值定理，某处导数为 $`-1/(\kappa_1-\kappa_0)`$。导数在两端都为零，分别在该点左右积分 $`|F''|`$ 即得。以 [026](026-box-average.md) 的示例 $`\alpha=\beta=0.01`$、$`[\kappa_0,\kappa_1]=[0.995,0.999]`$ 为例，$`\theta=-1`$ 时右端为 $`487.5`$，而带符号总和为 $`-1`$。

(6) 是连续模型的下界。并没有证明整数中一旦素数对稀少就有这种大幅抵消。特别是 028 的整数结论只给出短除数检验，(5) 中的标记能接近整个对数尺度。

## 5. 核验与下一步

[MarkDensity.lean](../lean/MarkDensity.lean) 用 Lean 4.36.0 及同 [009](009-marks.md) 的 Mathlib 严格通过，只有标准三公理。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/MarkDensity.lean
```

| 定理 | 已核验范围 |
| --- | --- |
| BOC.MarkDensity.short | 负号算子的读出点落在常值段 |
| BOC.MarkDensity.flat | 非空有限差分消去常数 |
| BOC.MarkDensity.marginal | (5) 中沿第二坐标的导数积分 |
| BOC.MarkDensity.variation | 导数端点为零、函数从 1 到 0 时二阶导数的绝对积分下界 |

形状积分、(2)–(5) 和 (6) 中从模型到一维积分的步骤为纸面推导。原题仍需逐个和数的算术约束。下一步检验能否把 (5) 的一部分移到整数上，先尝试可拆成左右两列的权，并查明哪段标记范围需要额外估计。
