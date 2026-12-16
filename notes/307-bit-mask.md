# 307 · 在低位网格上整组扣除主弧

2026-12-16 · [题面](../README.md) · [Lean](../lean/BitMask.lean)

[306](306-bit-guard.md) 的频率限制允许直接处理子空间表。现在把原积分中的主弧换成一份正交投影。在同一个 $`Q=Q_n`$ 的区间内，所有偶数可以共用同一组分母，无需知道任何素数对计数。

## 1. 要比较的两个平方和

沿用 [305](305-bit-cubic.md) 的低位长度 $`M`$、反射 $`R`$ 与 [306](306-bit-guard.md) 的 $`F_v`$，只取第一坐标为 1 的向量。写

```math
 \widehat F_v(\xi)=\sum_{r=0}^{M-1}F_v(r)e(r\xi/M),\qquad
 e(t)=\exp(2\pi i t).
```

下文构造 $`\mathcal D_Q\subseteq[1,Q]\cap\mathbb Z`$。令 $`P`$ 为低位网格上频率满足下式的正交投影，对每个 $`v`$ 单独作用。

```math
 \|\xi/M-j/q\|_{\mathbb R/\mathbb Z}\le Q^2/M
 \quad\text{对某个 }q\in\mathcal D_Q,\ (j,q)=1 .
```

令 $`G=(1-P)F`$，$`(\mathcal R G)_v(r)=G_{Rv}(-r)`$，$`G_\pm=(G\pm\mathcal R G)/2`$。定义

```math
 \mathcal E(f)=\frac1{2L}\sum_{j=1}^L\sum_{v,r}
            |f_v(r+2^j)-f_v(r)|^2 .
```

则对每个充分大的偶数有

```math
 \boxed{\frac{J(n)}n=\frac{H^2}n
    \big(\mathcal E(G_+)-\mathcal E(G_-)\big)+o(1).} \qquad (1)
```

两个平方和都由同一个零一子空间表给出。它们衡量低位平移差，短位串的反射由高位三次幂的二元线性变换完成。未得到两者之差的所需下界。

## 2. 同一组分母适用整个区间

记 $`T_0(x)=\int_{-x}^x(\sin(\pi t)/(\pi t))^2\,dt`$，$`c_q`$ 为 Ramanujan 和。要求对所有整数 $`|w|\le 2^{\sqrt Q+3}`$ 同时有

```math
 \left|\sum_{q\le Q}
 \frac{\mu(q)^2c_q(w)}{\varphi(q)^2}
 \left(\mathbf1_{q\in\mathcal D_Q}-T_0(Q/q)\right)\right|
 \le 2Q^{-1/16}. \qquad (2)
```

这包括所需的中心和全部移位。对 $`q\le Q^{3/4}`$ 全取。因 $`1-T_0(x)\ll1/x`$、$`|c_q(w)|\le\varphi(q)`$ 及 $`q/\varphi(q)\ll1+\log\log Q`$，这一段误差为 $`O(Q^{-1/4}(1+\log\log Q))`$。

其余分母以概率 $`T_0(Q/q)`$ 独立选择，一个分母内的分数共同取舍。对任意 $`w`$，各项取值区间长度的平方和至多

```math
 \sum_{q>Q^{3/4}}^{Q}\varphi(q)^{-2}\le Q^{-3/4+o(1)} .
```

按 [300 第 2 节](300-bit-band.md) 的指数矩证明，每个零一变量乘以系数后对数矩母函数的二阶导数至多为系数平方的四分之一。故尾段误差大于 $`Q^{-1/16}`$ 的概率至多 $`2\exp(-Q^{5/8-o(1)})`$。对全部 $`w`$ 求并仍趋零，证得所需集合存在。可取满足 (2) 的字典序首个集合。这里并未给出快速搜索算法。

## 3. 把保留频率读成原主弧

对实列表 $`f`$ 定义

```math
 B_\delta(f)=\frac1M\sum_\xi e(-\delta\xi/M)
            \sum_v\widehat f_v(\xi)\widehat f_{Rv}(\xi).
```

由 305 式 (1) 的第一坐标版本及卷积，
$`B_\delta(F)=r_{n+\delta}+O(nh^2/H^3)`$。现在计算 $`B_\delta(PF)`$。投影范围包含在 306 的 $`\mathcal B_0`$ 中，且在变号下不变。故可把 $`PF`$ 换成单点列 $`PX`$，误差 $`o(n/H^2)`$。再将每个素数指示乘以 $`(\log p)/H`$，所得列记为 $`Y`$。由 [003 第 1 节](003-energy.md)，$`\|Y-X\|^2\ll n/H^3`$。配合 306 对 $`PX`$ 的平方界，这次替换误差也是 $`o(n/H^2)`$。

固定既约频率 $`c=j/q`$，用圆周上的邻近代表写 $`\xi/M=c+\beta`$，$`|\beta|\le Q^2/M`$。这些邻域不交。令

```math
 I_u=[0,M]\cap[a-uM,a+n-uM],\qquad
 W_u(\beta)=\int_{I_u} e(\beta r)\,dr.
```

用 [001 第 2 节](001-multiples-of-six.md) 同一 Siegel–Walfisz 估计，对区间两端分部求和，对任意固定 $`A`$ 有

```math
 H\widehat Y_{v(u)}(\xi)
  =\frac{\mu(q)}{\varphi(q)}e(c(a-uM))W_u(\beta)+O_A(nH^{-A}).
```

确实，分部求和与合并余类代价至多 $`O(q(1+Q^2))`$，短端点及低段截断另损失 $`O(\sqrt n H)`$，可先取更大的对数节省。因 $`T,n/M`$ 及入选频率数都至多为 $`H`$ 的固定次幂，归一化 $`H^2/(Mn)`$ 后总误差趋零。

写 $`u'=T-1-u`$，由 $`2a+n=TM`$ 得 $`I_{u'}=M-I_u`$，故 $`W_{u'}=e(\beta M)\overline{W_u}`$。两个素数因子连同平移的总相位为

```math
 e\big(c(M-n)+\beta M-\delta(c+\beta)\big)
 =e(-c(n+\delta))e(-\delta\beta).
```

最后一因子可换成 1，因为 $`|\delta\beta|\le\sqrt n Q^2/M`$，即使乘任意固定对数次幂也趋零。对同一个 $`c`$，连续区间上的 Fourier 级数 Parseval 给出

```math
 \frac1M\sum_{\xi\in\mathbb Z}
  |W_u((\xi-Mc)/M)|^2=|I_u|.
```

这属于带相位的区间指示函数。由 $`|W_u(\beta)|\ll1/|\beta|`$，只取 $`|\xi-Mc|\le Q^2`$ 的尾损失为 $`O(M/Q^2)`$。对 $`u`$ 求和用 $`\sum|I_u|=n,\ TM<8n`$，再对分母求和只额外乘 $`\sum_{q\le Q}1/\varphi(q)\ll(1+\log Q)^2`$。因此

```math
 \frac{H^2}n B_\delta(PF)=
 \sum_{q\in\mathcal D_Q}\frac{\mu(q)^2c_q(n+\delta)}{\varphi(q)^2}
 +o(1).
```

按 (2) 与 001 的计算，这正是原题和数 $`n+\delta`$ 的主弧积分除以 $`n`$，差 $`o(1)`$。这里需要互补高位窗口的相位，单独保留每个高位的区间长度不能直接得到结论。

## 4. 留下的符号

投影与其补集的频率不交，故 $`B_\delta(G)=B_\delta(F)-B_\delta(PF)`$。结合 [275 第 4 节](275-axis-error.md) 的去权和 001 的截平误差，得到

```math
 J(n)/n=H^2\big(B_0(G)-\overline B(G)\big)/n+o(1)
```

其中横线为非零移位平均。平移平均是自伴算子，和 $`\mathcal R`$ 交换。恒等减去平移平均的二次型就是 $`\mathcal E`$，分别在反射的两个特征空间展开便得 (1)。

[BitMask.lean](../lean/BitMask.lean) 严格核验七条有限声明，限标准三公理子集，包括窗口、相位、平方差、互补选择、替换和方差。统一选取、解析估计和整体归约为纸面证明。下一步需在保持子空间表结构的条件下证明 (1) 右侧主项逐大偶数至少为 $`-1/1152+\eta`$，其中 $`\eta>0`$ 固定。
