# 084 · 先投影二次幂移位，再扣除主弧

2026-12-14 · [题面](../README.md) · [Lean](../lean/OddShiftFactor.lean)

[069](069-progression-projection.md) 式 (1) 取 $`t=0`$，其余条件不变。下面在同一套纸面估计下得到

```math
 \frac1N\sum_{m\in\mathcal A}\frac{J(m)}m
 =U_D(x;0)+O(h^{-6}),\qquad h=\log\log n.
```

关键是把辅助弧和题面主弧的移位都保留到数列平均之后。

## 1. 先把分母限制到步长的约数

沿用 [059](059-exterior.md) 第 2 节的全圆替换和去截断，归一化代价为 $`O(H^2/\sqrt n+1/H)`$。辅助弧外仍由 069 第 2 节给出 $`O(H^{-3})`$。对中心及每个 $`v=m\pm2^\ell`$，辅助弧用 [067](067-incomplete-beta.md) 式 (1)，归一化时另乘 $`v/m=1+O(n^{-1/2})`$。按 069 第 3 节，因 $`|v-x|\le y+\sqrt{2n}`$，以 $`V_{ij}(x)`$ 代替 $`(v/m)V_{ij}(v)`$ 并恢复分母上限 $`Q`$，合计代价

```math
 \ll h^{25}(H^{-2}+n^{-1/2})+he^{-h}.
```

在每段 $`L_m`$ 固定的数列上分别应用 069 式 (4)。设段长为 $`N'`$，对既约频率有

```math
 \frac1N\sum_{m\in\mathcal B}e(-av/q)
 =\frac{N'}N\mathbf1_{q\mid D}e(\mp a2^\ell/q)+O(q/N).
```

分母始终用总长，即使一段只有一个点也成立。至多两段，每段移位权绝对值之和为一。辅助弧投影误差合计 $`O(Q^3/N)`$。题面主弧按 [056](056-progression-spread.md) 第 3 节先固定上限再投影，代价 $`O(H^{-8}+h/H+q_0^3/N)`$。至此中心正好给出所需的 $`U_D(x;0)`$。

## 2. 移位中含零点的配对

令 $`R=\mathrm{lcm}(d_i,d_j)`$。投影后只需考虑 $`R\mid D`$，故 $`R\mid m`$。若有非主特征，令 $`d_o`$ 为其导子的奇部。由 $`(d_o,2^\ell)=1`$ 得

```math
 d_o\mid b_v=\frac R{(R,v)}.
```

由 [068](068-conductor-blocks.md) 式 (4)，大导子满足 $`\log d_o\gg H/k`$。小导子只可能有例外实零点，由 059 第 3 节仍有 $`\log d_o/h\to\infty`$。主特征在表内只有极点。故对段内任一实际代表 $`v`$，由 [065](065-unit-average.md) 式 (6)，

```math
 \left|\sum_{q\mid D} C_q(v)\right|
 \le\sum_{q\ge1}|C_q(v)|\ll h b_v^{-1/3}\ll h^{-7}.
```

有限和仅依赖移位余类。单端绝对权和有界，故所有此类配对的总误差仍为 $`O(h^{-7})`$。

## 3. 两个极点

此时辅助弧给出 $`\mathfrak S_D(\pm2^\ell)`$。对平方自由 $`q\mid D`$，Ramanujan 和的绝对值为一，因为奇素因子均不整除移位，而模二的因子等于一。利用 $`1-T(u)\ll1/u`$，与题面主弧之差至多为常数乘

```math
 \sum_{q\mid D}\frac{\min(1,q/q_0)}{\varphi(q)^2}
 \le q_0^{-1/2}\sum_{q\ge1}\frac{\sqrt q}{\varphi(q)^2}
 \ll H^{-1}.
```

最后一步用 $`\varphi(q)\gg q^{7/8}`$。合并各项后，最大误差来自 067 的 $`O(h^{-6})`$。

## 4. 回到窗口

沿用 [078](078-phase-erase.md) 的 $`L=H/h^3`$，允许 $`|v|\le2L`$。按 [077](077-parity-laplace.md) 第 2 节固定表，实部截点和高度截点的贡献分别为 $`O(h^{-12})`$ 和 $`O(h^{-7})`$。分母截点变动仍花费 $`O(h^{-2})`$，固定振幅花费 $`O(k/h^2)`$。因此 [083](083-window-test.md) 中现在可以取

```math
 e=O(k/h^2)=o(1/h).
```

若 $`\min A\le-1/h`$，充分大时可取 $`\tau=1/(2h)`$ 检出，阶数不变。尚未证明这种负值存在，也没有控制单个偶数的弧外系数。

Lean 4.36.0 严格通过 BOC.OddShiftFactor.survives 和 BOC.OddShiftFactor.shift，公理限于标准三项。两者证明第 2 节的整除关系，分别覆盖互素移位和二次幂移位。分析估计均为纸面推导。
