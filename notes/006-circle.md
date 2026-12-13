# 006 · 固定素数截断时的全圆系数和双向移位

2026-12-14 · [题面](../README.md) · [三项输入](005-reduction.md) · [全圆源码](../lean/Circle.lean) · [移位源码](../lean/Shift.lean)

**本地 Lean 已核验。** 先去掉题面中的小截断项。对任意可测集合 $`B\subseteq\mathbb R`$，在 $`[0,1]`$ 内取其补集作积分域。对每个 $`n\ge 2`$，都有

```math
\Re\int_{[0,1]\setminus B}(1-K_n(t))S_n(t)^2 e(-nt)\,dt
= R(n)-AR-\big(M_B(n)-AM_B\big).
```

这里 $`M_B(m)`$ 是 $`S_n(t)^2e(-mt)`$ 在 $`B\cap[0,1]`$ 上积分的实部，$`R(m)`$ 是 [005](005-reduction.md) 中的有序素数对权重和。$`A`$ 对 $`n\pm2^j`$ 作对称平均。整个等式只使用同一个 $`S_n`$ 和同一个 $`B`$，没有奇偶性假设，也不需要关于素数分布的假设。

## 全圆积分怎样选出有序对

设 $`a,b`$ 是任意实权，记 $`S_a(t)=\sum_{k=0}^n a_k e(kt)`$，同样定义 $`S_b`$。对自然数 $`m`$ 有复数等式

```math
\int_0^1 S_a(t) S_b(t) e(-mt)\,dt
=\sum_{\substack{0\le k\le n\\ k\le m,\ m-k\le n}}a_k b_{m-k}.
```

展开后，只有 $`k+\ell=m`$ 的项留下。先检查 $`k\le m`$，再以自然数减法写 $`\ell=m-k`$。第二坐标的上界也不能省略。例如 $`m=n+2`$ 时，$`k=1`$ 会给出超出原范围的 $`\ell=n+1`$。将两组权都取成题面的高素数权得到 $`R(m)`$，积分的虚部恰为零。

## 两个频率的符号

若 $`d\le n`$，余弦恒等式为

```math
\cos(2\pi dt)e(-nt)
=\frac{e(-(n-d)t)+e(-(n+d)t)}{2}.
```

对 $`1\le j\le L_n`$，Lean 验证了 $`2^j\le n`$，其中 $`L_n=1`$ 的小参数也包含在内。将等式乘以 $`S_n^2`$ 后在同一集合积分并求平均，再用全圆减去 $`B`$ 上的系数，就得到开头的等式。符号与[公开讨论的勘误](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5445#discussioncomment-20131984)一致。

## 复核与边界

| 文件 | 核验的主要结论 |
| --- | --- |
| `Circle.lean` | `BOC.phase_orth`、`BOC.wave_conv`、`BOC.full_tone` |
| `Shift.lean` | `BOC.shift_le`、`BOC.cos_tone`、`BOC.kernel_coeff`、`BOC.coeff_compl`、`BOC.split_coeff` |

使用 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，只依赖标准三公理。将 [Reduction.lean](../lean/Reduction.lean) 与这两个文件放在同一目录，使用包含该目录和锁定 Mathlib 编译产物的 `LEAN_PATH`，依次执行

```sh
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Reduction.olean Reduction.lean
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Circle.olean Circle.lean
lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Shift.lean
```

这一步证明了 [001 第一节](001-multiples-of-six.md) 中去掉小截断后的精确等式。下一步须把截断损失压到 $`o(n)`$，并代入实际主弧。主弧比较与逐偶数的算术下界仍未在 Lean 中解决，原题未获验收。
