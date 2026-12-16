# 443 · 半步差把同向检验化为反射奇偶两项

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightIora.lean)

[442](442-height-stilt.md) 在符号立方体上得到一个正半定算子。现在两端可以用**同一个测试**，但第二端须先反射再反号。这个符号决定哪一个平方范数需要下界。

## 1. 移位分成两个半步

沿用 [440](440-height-pipit.md) 的 $`I,P,w,H,h`$。在 $`I`$ 上定义反射 $`(\mathcal R v)_i=v_{n-i}`$。对 $`1\le j\le L`$，置

```math
 d=2^{j-1},\qquad v_i=w(i-d)-w(i+d),\qquad
 A_j=v/\|v\| .
```

支撑在 $`[-d,n+d]\subset I`$，反射仍在 $`I`$，没有循环回卷。用 $`e(t)=\exp(2\pi it)`$，$`v`$ 的指数和为 $`D(t)=(e(dt)-e(-dt))S_n(t)`$。负反射的指数和为 $`-e(nt)\overline{D(t)}`$。因此

```math
 -D(t)^2 e(-nt)
 =2(1-\cos(2\pi\,2^jt))S_n(t)^2 e(-nt).
```

令 $`J_j`$ 为题面次弧上权 $`1-\cos(2\pi\,2^jt)`$ 的积分实部，未截平。取实内积得

```math
 \langle v,(1-P)(-\mathcal R v)\rangle=2J_j,\qquad
 J(n)=L^{-1}\sum_j J_j+O(n/H). \qquad (1)
```

由 [439 第 3 节](439-height-linnet.md) 的二幂差上筛，两份平移的交叉项为 $`O(n)`$，故 $`\|v\|^2=2nH+O(n)`$。由 [003](003-energy.md) 的逐和数上筛和 [107](107-marked-paths.md) 的一根能量，$`|J_j|\ll nh`$。所以一致有

```math
 r_j=\langle A_j,(1-P)(-\mathcal R A_j)\rangle
 =J_j/(nH)+O(h/H^2),\qquad |r_j|\ll h/H.
```

## 2. 先在共同符号上取条件均值

令 $`f_j(x)=\mathrm{sgn}\langle A_j,x\rangle`$，平局取零。它比较的是 [438](438-height-redstart.md) 的分组系数公因数，每个端点的重数为 $`x_{i+d}-x_{i-d}`$，绝对值至多 2，每组原始对数高度至多 $`O(nH)`$。两侧都用这一个比较。

取 442 的 $`T`$，令 $`F_j=Tf_j`$。$`P`$ 的元素只依赖下标差的绝对值，所以与 $`\mathcal R`$ 交换，442 的各个矩阵也如此。重抽振幅和噪声的分布在反射下不变，因此 $`T`$ 与符号上的反射交换。令 $`F_j^\pm(x)=(F_j(x)\pm F_j(\mathcal R x))/2`$，范数用均匀概率。由 442 式 (1)，

```math
 \begin{aligned}
 b_j&=\mathbb E[f_j(y_1)f_j(-\mathcal R y_2)]
 =-\mathbb E[F_j(x)F_j(\mathcal R x)]\\ &=\|F_j^-\|^2-\|F_j^+\|^2 .
 \end{aligned}
```

用 [442 式 (4)](442-height-stilt.md)，两向量的最大坐标都是 $`O(\sqrt{H/n})`$，平局概率 $`O(H^{-3})`$。因此 $`b_j=(2/\pi)\arcsin r_j+O(H^{-3})`$。平均后得到

```math
 \boxed{\frac{\pi H}{2L}\sum_j
 (\|F_j^-\|^2-\|F_j^+\|^2)=J(n)/n+O(h/H).} \qquad (2)
```

一个待证的充分条件是，对所有充分大偶数，

```math
 \boxed{L^{-1}\sum_j b_j\ge-\frac1{1152\pi H}.} \qquad (3)
```

## 3. 同一算子下的检验

用 [431](431-height-swift.md) 的两份固定素数子集，在该篇的目标中心序列上重做比较。沿用同一个 $`P,T`$，取相同的步长，删掉的位置在 $`w`$ 中置零。每份样本比完整输入少 $`O(nh/H^2)`$ 项，故两个平移各自的模平方改变至多 $`O(nh)`$，交叉项仍为 $`O(n)`$。因此这次 $`\|v\|^2=2nH+O(nh)`$，每个 $`J_j`$ 的上界照旧，(2) 中的误差变为 $`O(h^2/H)`$，仍趋于零。

于是对正样本 $`H L^{-1}\sum_j b_j\to0`$，负样本却有 $`H L^{-1}\sum_j b_j\to-\infty`$。这两个样本都有相对密度一，移位边在选中中心逐边相同。两份实验都有 (1) 的半步结构、442 的正半定性和完全相同的符号生成规则。仅用这些结构和上述数量级不能推出 (3)。负样本修改了完整素数权，完整题面没有受到反驳。

下一步把共同符号上的函数按 Walsh 次数分开，检验正负部分的差主要来自哪些次数，以及高次能否独立限制一次项。

Lean 核验支撑、反射负号、两步相位、奇偶分解和余量。实际积分、筛估计、条件均值的反射对称与样本分离为纸面推导。
