# 298 · 位翻转、平移平均与反射符号

2026-12-16 · [题面](../README.md) · [Lean](../lean/BitFlip.lean)

[297](297-axis-part.md) 的极点分组丢失了合并时的抵消。这里直接让每个二进位占一条腿，取相同的二阶正交变换。算术加法的进位使它与翻转一位不同，但对坐标原点取平均即可精确转换。以下是实张量恒等式，尚未给出算术张量几何中的局部估计。

## 1. 先扣去实际主弧

令 $`H=\log n`$，$`D=2^k`$ 取在 $`[nH^6,2nH^6)`$ 内，$`G=\mathbb Z/D\mathbb Z`$。用 $`0,\ldots,D-1`$ 作代表。以 $`w`$ 表示题面的高段素数对数权，在区间外补零。定义

```math
 F(x)=w(x)-2{\bf1}_{0\le x\le n,\ x\ {\rm odd}},\qquad
 \widehat F(r)=D^{-1}\sum_x F(x)e(rx/D).
```

用原题的次弧 $`\mathfrak m_n`$，取 $`\widehat U(r)={\bf1}_{\mathfrak m_n}(r/D)\widehat F(r)`$。对称性保证 $`U`$ 实值。写 $`R_U(a)=\sum_x U(x)U(a-x)`$，全部加法在 $`G`$ 中。则

```math
 \frac Jn=\frac1n\left(R_U(n)-
 \frac1{2L}\sum_{j=1}^L\left(R_U(n+2^j)+R_U(n-2^j)\right)\right)+o(1).
 \qquad (1)
```

先按 [001](001-multiples-of-six.md) 去截平，代价 $`O(n/H)`$。在连续次弧上，所减奇数列的指数和模长至多 $`O(1/\|2t\|)`$，双竖线表示到最近整数的距离。分母 1 和 2 的主弧使其次弧平方积分为 $`O(n/Q_n)`$。由 $`w`$ 的全圆能量 $`O(nH)`$ 和 Cauchy，不计归一化的改权误差为 $`O(n\sqrt{H/Q_n})`$。

全圆用网格求和完全精确，因次数绝对值小于 $`D`$。主弧总长 $`O(Q_n^2/n)`$，端点数 $`O(Q_n^2)`$。去指示函数的被积式大小和导数分别为 $`O(n^2),O(n^3)`$，故网格误差为 $`O(n^2 Q_n^2/D)=o(n)`$。最后利用指示函数平方等于自身以及循环正交，即得 (1)。这一步保留了主弧边界的实际位置。

## 2. 一个有符号平方和

记 $`x_j`$ 为从 0 编号的二进位，$`\sigma_j x=x+(1-2x_j)2^j`$。对位集合 $`S\subseteq\{0,\ldots,k-1\}`$ 写

```math
 \chi_S(x)=(-1)^{\sum_{j\in S}x_j},\qquad
 a_S(z)=D^{-1}\sum_x U(x+z)\chi_S(x),\qquad z^*=n+1-z .
```

令 $`\epsilon_S=(-1)^{|S|}`$，$`\lambda_S=2|S\cap\{1,\ldots,L\}|/L`$，以及 $`b_S^\pm(z)=(a_S(z)\pm\epsilon_S a_S(z^*))/2`$。则

```math
 \boxed{\frac Jn=\frac Dn\,\mathbb E_z
  \sum_S\lambda_S\left(b_S^+(z)^2-b_S^-(z)^2\right)+o(1).} \qquad (2)
```

确实，固定 $`y=x+z`$，在全部 $`z`$ 中，$`x_j`$ 等于 0 和 1 各占一半。故 $`\sum_x U(x+z)U(n-z-\sigma_j x)`$ 的平移平均恰为两个移位配对数的平均。第二列在翻转前为

```math
 U(n-z-x)=U((D-1-x)+z^*).
```

逐位取补给出符号 $`\epsilon_S`$，一次翻转给出 $`(-1)^{{\bf1}_{j\in S}}`$。用 Walsh 正交并减去翻转平均，得到 $`\lambda_S\epsilon_S a_S(z)a_S(z^*)`$，拆平方即 (2)。加一来自取补，不能直接把 $`z^*`$ 换成 $`n-z`$。

## 3. 删去一组坐标时的统一代价

以 $`a^F_S`$ 表示把 $`U`$ 换成 $`F`$。对每个 $`S`$ 分别有

```math
 \mathbb E_z a_S(z)^2 =
 \sum_{r/D\in\mathfrak m_n}|\widehat F(r)|^2
 \prod_{j\in S}\sin^2(\pi 2^jr/D)
 \prod_{j\notin S}\cos^2(\pi 2^jr/D)
 \le\mathbb E_z a^F_S(z)^2 . \qquad (3)
```

展开循环傅里叶逆变换，对 $`z`$ 作正交，再逐位分解 $`\chi_S`$ 与单个指数的内积，就得到这些因子。右端只比左端多主弧上的非负项。因此对任何集合族 $`\mathcal A`$，若

```math
 \frac Dn\sum_{S\in\mathcal A}\mathbb E_z a^F_S(z)^2=o(1),
```

则可从 (2) 删去它。因为 $`z\mapsto z^*`$ 是置换，两平方之和的均值恰为 $`\mathbb E_z a_S(z)^2`$，而 $`0\le\lambda_S\le2`$。这里不要求单次平移也满足 (3)。

下一步检验低阶坐标，须将未平移的算术输入转移到 $`F(x+z)`$，还要处理区间截断。最终仍需在留下的坐标上证明 (2) 右端主项逐大偶数至少为 $`-1/1152+\eta`$，某个固定 $`\eta>0`$ 就够。只控制平方总量不能确定符号。

[BitFlip.lean](../lean/BitFlip.lean) 严格核验五条有限声明，限标准三公理子集。包括一般交换群的配对平均、反射、平方拆分及在正交与特征值假设下的对角化。二进实例、网格误差及 (1) 至 (3) 的整体论证为纸面证明，原题未证。
