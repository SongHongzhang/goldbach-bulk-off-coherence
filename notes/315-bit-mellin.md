# 315 · 平移两列后删除乘法特征

2026-12-16 · [题面](../README.md) · [Lean](../lean/BitMellin.lean)

对 [314](314-bit-prime.md) 中每个候选素模数，可以先挑一个低位平移，再看全部系数，任删少量行、列及乘积特征。这里的四阶矩是有限恒等式，不用 GRH。估计只把下界问题留给其余项。

## 1. 原点不动时的主项

令 $`M`$ 为该素数，$`N=M-1`$，$`e_M(x)=\exp(2\pi i x/M)`$。写 $`f=\sum_u X_u`$，取正号的加法变换 $`F(\xi)=\sum_r f(r)e_M(r\xi)`$。以 $`\Omega`$ 表示 [307](307-bit-mask.md) 的整组频率，$`K(\xi)`$ 表示 $`e_M(-\delta\xi)`$ 在 $`\delta=\pm2^j,\ 1\le j\le L`$ 上的平均。未舍入量为

```math
 B=\langle f,U f(-\,\cdot)\rangle
   =\frac1M\sum_{\xi\ne0}F(\xi)^2
           (1-K(\xi))\mathbf1_{\xi\notin\Omega}.
```

反射给出平方，零频的权为零。对非零频率写 $`F=\sum_\chi c_\chi\chi`$，其中 $`c_\chi=N^{-1}\sum_{\xi\ne0}F(\xi)\overline{\chi(\xi)}`$。令 $`\tau(\chi)=\sum_{\xi\ne0}\chi(\xi)e_M(\xi)`$。有

```math
 c_1=f(0)-\frac1N\sum_{r\ne0} f(r),\qquad
 c_\chi=\frac{\tau(\bar\chi)}N\sum_{r\ne0} f(r)\chi(r)
 \quad(\chi\ne1).
```

置 $`E_\rho=N^{-1}\sum_{\xi\in\Omega\setminus\{0\}}(1-K(\xi))\rho(\xi)`$。在移位平均中正负号成对，用换元 $`\xi\mapsto\pm2^j\xi`$ 得

```math
 \begin{aligned}
 B&=\frac NM\sum_{\chi,\psi}c_\chi c_\psi m_{\chi\psi},\\[2pt]
 m_1&=\frac MN-E_1,\\[2pt]
 m_\rho&=-\frac{\tau(\rho)(1+\rho(-1))}{2LN}
                 \sum_{j=1}^L\overline{\rho(2)}^j-E_\rho
                 \quad(\rho\ne1).
 \end{aligned} \qquad (1)
```

奇特征的移位项消失。若 $`\rho(2)=1`$，几何和等于 $`L`$，即使非主也不能一律省下这个因子。其余情形几何和的模至多 $`\min(L,2/|1-\rho(2)|)`$。因 $`|\Omega|\ll Q^4`$，每个 $`E_\rho`$ 至多 $`O(Q^4/M)`$，不能据此将所有修正项一同删掉。

在 (1) 中，$`\chi\psi=1`$ 的全部贡献恰为

```math
 m_1\left(\sum_r f(r)f(-r)-F(0)^2/M\right).
```

这是先对乘法特征作正交求和，再补回加法零频。把两列换成 $`\sum_u\alpha_u X_u`$ 和 $`\sum_k\beta_k X_{T-1-k}`$，其中 $`|\alpha_u|=|\beta_u|=1,\ \alpha_u\beta_u=1`$，用双线性乘积代替平方。314 的非对角绝对和仍适用。对真实中心对，若 $`r\ne0`$，高位满足 $`u=k`$，故乘积权仍为 1。$`r=0`$ 处至多损失 $`O(T^2)`$。即使改变非对角主项和零频修正，也不能用这种改权消去对角真实计数。

## 2. 使乘积主特征的系数精确为零

先把投影施于输入，记 $`A=F\mathbf1_{\Omega^c}`$。两列同时平移 $`b`$，令 $`c_\chi(b)`$ 为 $`A(\xi)e_M(b\xi)`$ 的乘法系数。保留全正号。于是

```math
 B=\frac NM\sum_{\chi,\psi}c_\chi(b)c_\psi(b) m_{\chi\psi}(b),
 \qquad
 m_\rho(b)=\frac1N\sum_{\xi\ne0}
 (1-K(\xi))e_M(-2b\xi)\rho(\xi).
 \qquad (2)
```

删去 $`2b=0`$ 或某个 $`2b+\delta=0`$ 的至多 $`2L+1`$ 个原点。在其余原点，常数特征的两个加法和平均值同为 $`-1`$，故 $`m_1(b)=0`$。对非主特征，

```math
 m_\rho(b)=\frac{\tau(\rho)}N\left(
 \bar\rho(-2b)-\mathbb E_\delta\bar\rho(-2b-\delta)\right),
 \qquad |m_\rho(b)|\le2\sqrt M/N .
```

Gauss 和的模由展开模平方并按两个变量之比分组得到。矩阵 $`(m_{\chi\psi}(b))`$ 的算子范数至多 2，因为它是两个酉特征变换中间夹着模至多 2 的对角乘子。这里把主项移入其余项，等式的总值不变。

## 3. 一次平移的四阶矩

对任意复列 $`A`$，令 $`V=\sum_\chi|c_\chi(b)|^2=N^{-1}\sum_{\xi\ne0}|A(\xi)|^2`$。对全部 $`b`$ 均匀平均，有

```math
 \boxed{\mathbb E_b\sum_\chi |c_\chi(b)|^4
   =\frac{2(\sum |A|^2)^2-\sum |A|^4}{N^3}
   \le 2V^2/N.} \qquad (3)
```

展开后，平移平均要求 $`x+y=z+w`$，特征和要求 $`xy=zw`$，同时给出因子 $`N`$。域上 $`(x-z)(x-w)=0`$，故只剩两种重排。全相等时两者重合，须减去一次。

由 314 第 5 节以及加法 Parseval，$`V\ll n/H`$。至少一半的原点同时满足第 2 节的非零条件与 $`\sum|c_\chi(b)|^4\le8V^2/N`$，此处取充分大的 $`n`$。固定这样的原点，任意至多 $`r`$ 行所含输入的二范数至多 $`(8r/N)^{1/4}\sqrt V`$。先删行再删剩下的列，用矩阵范数界。最后在余项中每删一种乘积，只涉及一条部分置换，用 Gauss 界和 Cauchy 即可。

若 $`B'`$ 是任删至多各 $`r`$ 行、列和 $`s`$ 种乘积所得的和，便有

```math
 \boxed{\frac{H^2}n|B'-B|
   \ll H\left((r/N)^{1/4}+s/\sqrt M\right).} \qquad (4)
```

因此可以取 $`r=o(M/H^4),\ s=o(\sqrt M/H)`$。例如可删掉主行主列。若删项破坏共轭对称性，取实部使用。

## 4. 原下界留下的条件

[096](096-step-recovery.md)、[097](097-jacobi-prune.md)、[098](098-dilation-frame.md) 用光滑实窗口恢复完整奇异级数下的误差。这里 $`M\asymp n/H`$，对固定中心只取低位平移，主弧仍由 307 的截断决定。[004](004-truncation.md) 已说明完整中心级数与截断之间可能有大差距。

逐大偶数，在占固定正比例的候选模数上，各取一个上述好原点及一种允许的删法，证明 $`H^2\Re B'/n\ge-1/1152+\eta`$，其中 $`\eta>0`$ 固定，就能经 (4) 与 314 式 (1) 推出原题。也能用一半余量返回 314 式 (5) 及 [311](311-bit-pin.md) 的四点比较。算子范数本身只给 $`O(H)`$，尚缺带符号的估计。

[BitMellin.lean](../lean/BitMellin.lean) 严格核验七条有限声明，包括互逆权、双和展开、域上重排、碰撞计数、删项不等式及零频代数，限标准三公理子集。特征正交的应用、四阶矩合成与整体归约为纸面证明。原题未证。
