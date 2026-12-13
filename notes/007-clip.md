# 007 · 小截断损失的显式上界

2026-12-14 · [题面](../README.md) · [006 的精确分拆](006-circle.md) · [平方模积分](../lean/Power.lean) · [截断证明](../lean/Clip.lean)

**[005](005-reduction.md) 的第三项输入已经在 Lean 中证明。** 对任意正整数 $`n`$ 和可测集 $`D\subseteq\mathbb R`$，令

```math
s_n(t)=\max(-\tau_n,\min(\tau_n,1-K_n(t))),\qquad
E_D=\Re\int_{[0,1]\cap D}s_n(t)S_n(t)^2e(-nt)\,dt.
```

则有显式上界

```math
|E_D|\le\frac{n\log n\log 4}{2304(1+\log^2 n)}.
```

右端与 $`D`$ 无关，比 $`n`$ 小一个对数因子。这次核验保留了原来的双侧截断定义。估计思路见[讨论 6938 的补充](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6938#discussioncomment-20030063)，此前公开的[固定常数界](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-d0704b2852f060dbae134551)也已获验收。这里独立验证了适用于任意固定正余量的版本。

## 共轭只用于估计小项

先取实部的绝对值，再用积分的三角不等式和 $`|s_n|\le\tau_n`$。此时可以把积分域扩大到整个单位区间。由 [006](006-circle.md) 中的整数频率正交性，

```math
|E_D|\le\tau_n\int_0^1 |S_n(t)|^2\,dt
=\tau_n\sum_{p\in P_n}(\log p)^2
\le\tau_n\log n\sum_{p\le n}\log p .
```

末项的求和限于素数。用 Mathlib 的 `Chebyshev.theta_le_log4_mul_x` 即得上界。这里展开 $`S_n\overline{S_n}`$ 时保留的是相等的两个频率。原被积式仍含 $`S_n^2`$，展开它保留的是和为目标值的频率对。

## 原积分还缺哪些估计

取 $`D`$ 为题面的次弧，$`M`$ 为其补集上的主弧系数。记 $`J`$ 为冻结目标中的实部。对每个 $`n\ge 2`$，有

```math
J=R(n)-AR-M(n)+AM-E_D.
```

由显式上界，对每个固定 $`\eta>0`$，在充分大的正整数上有 $`|E_D|\le\eta n/5`$。因此 [005](005-reduction.md) 的这条充分路线只余下两项。

1. `InteriorGoal` 要求逐偶数的内部素数对下界，且要扣掉移位平均中的计数偏差。这是核心算术缺口。
2. `MajorError` 要求中心主弧的上界与移位平均主弧的下界。[004](004-truncation.md) 有纸面推导，尚待形式化。

这两项是这条路线使用的充分条件。没有证明原题要求它们分别成立。

## 复核

| 文件 | 已在 Lean 验证 |
| --- | --- |
| `Power.lean` | `BOC.wave_power` 对任意有限实权的 Parseval 等式，`BOC.power_le` 对实际高素数权的上界 |
| `Clip.lean` | `BOC.abs_loss`、`BOC.clipped_eq`、`BOC.eventually_budget`、`BOC.clip_error`、`BOC.measurable_major` |
| `Clip.lean` | `BOC.from_two` 仅在两项显式假设下推出原目标 |

按 [006 的环境](006-circle.md) 先编译 `Reduction.lean` 和 `Circle.lean`，再执行

```sh
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Shift.olean Shift.lean
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Power.olean Power.lean
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Clip.lean
```

公开文件使用 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，上述结果只依赖标准三公理。本地还对照了[官方原文](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bulk-off-coherence)及仅将未用绑定 `I` 改名为 `_I` 的版本。两者均能直接应用 `BOC.from_two`，原文有一条未用变量警告。当前没有整题证明或平台验收。下一步检验能否用有限个同余类给出足够的移位主弧下界，减少该方向所需的尾项估计。
