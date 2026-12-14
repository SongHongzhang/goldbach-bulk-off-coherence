# 149 · 把移位分给每一对反射位置

2026-12-14 · [题面](../README.md) · [Lean](../lean/OrbitCharge.lean) · [稀疏反射](146-sparse-reflect.md) · [逐点间隔](147-mirror-quota.md)

沿用 146 的记号。记 $`P=P_n`$，$`S=n-P`$，$`I=P\cap S`$，写

```math
 E_0=\langle a,a\rangle,\quad r=P_n(a,a),\quad
 \ell=KRa,\quad g=\langle a,\ell\rangle,\quad d=D/E_0 .
```

这里 $`g`$ 取素数**和**的移位平均，与 146 中的素数差平均 $`W`$ 不同。以下构造一条实列 $`u`$，支撑在 $`P\cup S`$，只需每个位置的二幂邻居、它的反射及公共系数 $`d`$。它满足

```math
 \boxed{\displaystyle P_n(u,u)=B(a,a)-D=(1-\tau)r-g-D .}\qquad (1)
```

原有的每一个互补素数对都保留正贡献。与 [139](139-local-root.md) 合并，在 Dirichlet GRH 下，只需证明 $`P_n(u,u)\ge-1/1152`$ 对所有充分大的偶数成立。式 (1) 本身为有限恒等式。

## 1. 逐对分配

写 $`p'=n-p`$，对每个 $`p\in P`$ 取

```math
 z_p=(1-\tau)a(p')-\ell(p)-d\,a(p).
```

当 $`p\in I`$ 时，由 [147 第 1 节](147-mirror-quota.md)，$`\ell(p)\le(3/4)a(p')+1/2`$。因 $`d=O(h/H)`$，充分大时 $`z_p\ge a(p')/6`$。在这部分取

```math
 t_p=\tfrac12\left(\frac{z_p}{a(p')}+\frac{z_{p'}}{a(p)}\right),
 \qquad u(p)=a(p)\sqrt{t_p}.
```

这给出 $`2u(p)u(p')=a(p)z_p+a(p')z_{p'}`$，也包括中点。若 $`p\in P\setminus I`$，取 $`u(p)=a(p)`$、$`u(p')=z_p/2`$，其余位置取零。这些非配对素数和各自的反射位互不冲突。故 $`P_n(u,u)=n^{-1}\sum_{p\in P}a(p)z_p`$，即 (1)。

当 $`D\ge0`$ 时，非配对素数的反射位全非正。此时待证的充分条件可写成

```math
 \frac1n\sum_{p\in I} a(p)z_p+\frac1{1152}
 \ \ge\ \frac1n\sum_{p\in P\setminus I}a(p)(\ell(p)+d\,a(p)).
```

若 $`D<0`$，该不等式仍适用，右侧须保留符号。

## 2. 局部改动的平方代价

范数仍用 $`1/n`$ 归一化。令

```math
 \sigma^2=\frac1n\sum_{p\in P}\left(\ell(p)-\frac{g}{E_0}a(p)\right)^2 .
```

有

```math
 \|u-a\|^2
 =\frac{(D+g)^2}{4E_0}+\frac{\sigma^2}4+O(h^4/H^2),
 \qquad c_0g^2/H\le\sigma^2\ll 1/H \qquad (2)
```

其中 $`c_0>0`$ 为绝对常数。[106 式 (3)](106-critical-band.md) 给出 $`n^{-1}\sum_{p\in P}\ell(p)^2\ll 1/H`$，故 $`g=O(1)`$ 且方差有上述上界。[112 式 (1)](112-isolated.md) 保证至少 $`\gg n/H`$ 个 $`p\in P`$ 的所有移位配对都为空。它们有 $`\ell(p)=0`$ 且 $`a(p)>H/3`$，只保留这些平方即给出下界。

在 $`I`$ 上有更小的界

```math
 \frac1n\sum_{p\in I}\ell(p)^2\ll h^4/H^2 .
```

展开平方，两个不同移位 $`b,c`$ 要求 $`p,n-p,n+b-p,n+c-p`$ 都是入选素数。[107 式 (2)](107-marked-paths.md) 的四个根 $`0,n,n+b,n+c`$ 互异，计数至多 $`O(n(h/H)^4)`$，权至多 $`H^2`$。相同移位只剩三个根，但比例为 $`1/(2L)`$，同样足够。

由 $`|\sqrt t-1|\le|t-1|`$、配对权之比至多为 3，以及 [003](003-energy.md) 的 $`|I|\ll nh/H^2`$，得到

```math
 \frac1n\sum_{p\in I}\left((u(p)-a(p))^2+(\ell(p)+d\,a(p))^2\right)
 \ll \frac1n\sum_{p\in I}\ell(p)^2+(\tau^2+d^2)h
 \ll h^4/H^2 .
```

在余下的位置，平方改动恰为 $`(\ell(p)+d\,a(p))^2/4`$，计在反射端。将求和补到全部 $`P`$，按 $`a`$ 方向作正交分解即得 (2)。

## 3. 哪部分代价不可避免

在所有满足 $`P_n(v,v)=(1-\tau)r-g-D`$ 的有限实列中，平方距离 $`\|v-a\|^2`$ 的下确界为

```math
 \frac{(D+g)^2}{4E_0}+O(h^3/H^2).\qquad (3)
```

令 $`T=D+g+\tau r`$，$`f=a-v`$，$`w=\|f\|^2`$。由 $`T=2\langle f,Ra\rangle-P_n(f,f)`$，$`|P_n(f,f)|\le w`$，将 $`\|f-(T/(2E_0))Ra\|^2`$ 展开得

```math
 (1+|T|/(2E_0))w\ge T^2/(4E_0).
```

另一方向取 $`v=a-cRa`$，$`c=T/(E_0+\sqrt{E_0^2-rT})`$。展开得 $`2cE_0-c^2r=T`$。用 $`r=O(h)`$、$`T=O(h)`$ 和 $`E_0\sim H`$ 展开 $`c^2 E_0`$，两侧均给出 (3)。这里允许使用真实中心及总体移位和来确定系数。

因此第 1 节的局部构造比全局最优多付 $`\sigma^2/4+O(h^4/H^2)`$。当 $`g`$ 有固定正下界时，多付的量与 $`1/H`$ 同阶。这个代价不直接决定 (1) 的符号，中心正贡献能否覆盖右侧仍未解决。

[OrbitCharge.lean](../lean/OrbitCharge.lean) 按 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.OrbitCharge.positive、paired、single、radical 核验正性、逐对分配和根式界，variance、projection、scalar 核验平方分解、投影下界及全局系数。筛、渐近式及积分传递是纸面推导。
