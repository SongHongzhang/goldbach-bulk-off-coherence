# 111 · 用固定周期预测移位主弧

2026-12-14 · [题面](../README.md) · [谱分解](110-arc-transport.md) · [Lean](../lean/ArcDegree.lean)

记 $`H=\log n,\ h=\log H,\ L=L_n,\ Q=Q_n,\ P=P_n`$，$`u_x=(\log x)/\sqrt{nH}`$。第 110 篇的 $`G`$ 可以写成 $`G_s-K_c`$。这里 $`K_c,K_s`$ 是主弧上乘子分别为 1 和余弦平均 $`K_n`$ 的实对称矩阵，都已乘上 $`H`$。置

```math
 D_{xy}=\frac H{2L}\sum_{s=\pm2^j,\ 1\le j\le L}
 \mathbf1_{x+y=n+s},\qquad G_s=K_s-D.
```

设 $`d(x)`$ 是满足 $`n+s-x\in P`$ 的移位个数，自环计一次。下文只估计移位部分。中心主弧没有可用的独立移位平均。

## 1. 周期预测

令 $`W_y=\prod_{p\le y}p`$。用 $`\mathbb E_*`$ 表示先等概率选正负号，再把指数在所有涉及的奇素数上取一个共同完整周期。模 2 总取偶移位。定义

```math
 b_y(x)=\mathbb E_* \prod_{p\le y}\frac{p}{p-1}
 \mathbf1_{x\not\equiv n+s\bmod p},\quad
 \|f\|_{r,n}^r=\frac Hn\sum_{x\in P}|f(x)|^r .
```

对每个固定偶整数 $`r\ge2`$，所有充分大偶数和 $`3\le y\le h/50`$，有纸面估计

```math
 \begin{aligned}
 \|\sqrt{n/H}\,K_su-b_y\|_{r,n}^r &\ll_r y^{-1/6},\\[3pt]
 \|\sqrt{n/H}\,G_su-(b_y-(\log 2)d)\|_{r,n}^r &\ll_r y^{-1/6},\\[3pt]
 \|b_y\|_{r,n}+\|d\|_{r,n}&\ll_r 1 .
 \end{aligned}\qquad (1)
```

特别地 $`\|K_su\|_2+\|G_su\|_2\ll1`$。取固定 $`y`$ 后，预测只用模 $`W_y`$ 的数据。若把 $`x`$ 换成各素数上独立均匀的单位类 $`X`$，对任意固定的偶数剩余类族 $`n`$，有

```math
 \mathbb E_X|b_z(X)-b_y(X)|^r\ll_r y^{-1/6}\qquad(z\ge y\ge3).
 \qquad (2)
```

此处的剩余类族只要求逐素数给出 $`n\bmod p`$，在 2 处为零。因此有非负的 $`L^r`$ 极限。不能把该极限直接代入随 $`n`$ 变化的素数样本。

## 2. 保留截断积分

写 $`a=n+s`$，$`g_q(x,a)=\mu(q)c_q(x-a)/\varphi(q)`$，其中 $`c_q`$ 为 Ramanujan 和。用 $`\mathbb E_s`$ 表示实际的 $`2L`$ 个移位平均。[001 第 2 节](001-multiples-of-six.md) 的小模数估计在一个因子上使用，得到对任意固定 $`A`$ 一致成立的式子

```math
 \sqrt{n/H}\,(K_su)_x
 =\mathbb E_s\sum_{q\le Q}g_q(x,a)
 \Phi_{Q/q}((a-x)/n)+O_A(H^{-A}).
```

事实上，逐弧把素数和换为连续积分，再对既约分子求和即可。令 $`\mathrm{Si}(v)=\int_0^v(\sin t)/t\,dt`$，则

```math
 \Phi_B(z)=\int_{-B}^B\!\int_0^1 e((t-z)v)\,dt\,dv
 =\frac{\mathrm{Si}(2\pi Bz)+\mathrm{Si}(2\pi B(1-z))}{\pi}.
```

它绝对有界，在 $`[-1,2]`$ 上总变差 $`O(\log(2B))`$。将范数的素数测度换为 $`(\log x)/n`$，两者相差至多因子 3。展开偶次矩，固定移位与各分母后，每项可分解成周期部分在 $`X`$ 上的均值乘上连续部分在 $`x/n\in[0,1]`$ 上的积分，累积误差 $`O_{A,r}(H^{-A})`$。所需模数至多 $`Q^r`$，每个 $`|g_q|\le1`$，用 [Siegel–Walfisz 定理](https://dms.umontreal.ca/~andrew/CurrentEventsArticle.pdf#page=15) 逐类分部求和，按 $`r,A`$ 预留足够的对数节省。小于 $`\sqrt n`$ 的部分平凡估计即可。

## 3. 先取局部均值

取 $`r`$ 个独立移位，$`a_i=n+s_i`$。对素数 $`p`$ 有

```math
 g_p(X,a_i)=\frac{1-p\mathbf1_{X=a_i\bmod p}}{p-1}.
```

令 $`E_p`$ 为某个 $`a_i`$ 模 $`p`$ 为零或某两项同余。若 $`E_p`$ 不发生，对于任意非空指标集 $`I`$，令 $`k=|I|`$，则

```math
 \mathbb E_X\prod_{i\in I} g_p(X,a_i)
 =\frac{1-kp/(p-1)}{(p-1)^k}=O_r(p^{-2}).
```

这是因为指示量互斥，$`k=1`$ 时分子还有一次抵消。若 $`E_p`$ 发生，只保留一个因子的绝对均值，其余用 1，得 $`O(1/p)`$。在 2 处所有因子均为 1。于是对固定移位，

```math
 \sum_{q_1,\ldots,q_r\le Q}
 \left|\mathbb E_X\prod_i g_{q_i}(X,a_i)\right|
 \le B_*:=\prod_{p\le Q}(1+C_r v_p),\qquad
 v_p=p^{-2}+\mathbf1_{E_p}/p .
```

若要求至少一个分母含 $`p>y`$ 的素因子，右侧还可乘以 $`\min(1,C_r\sum_{y< p\le Q}v_p)`$，由标记这个素数再展开乘积可见。

由 [106 式 (4)](106-critical-band.md) 和 Hölder，$`\mathbb E B_*^2\ll_r1`$。确实，无重复时只用 $`a_i`$ 与各非零差的固定次矩，重复事件概率 $`O_r(1/L)`$，而乘积逐点至多 $`h^{O_r(1)}`$。由 [108 第 1 节](108-split-spectrum.md)，记 $`r_p`$ 为 2 模奇素数的阶，则

```math
 \mathbb E\sum_{y< p\le Q}v_p
 \ll_r \sum_{p>y}\left(p^{-2}+\frac1{p r_p}\right)
 +\frac1L\sum_{p\le Q}\frac1p
 \ll_r y^{-1/3}+h/H .
```

故由 Cauchy，含大素因子部分对偶次矩的贡献至多 $`O_r(y^{-1/6}+\sqrt{h/H})`$。这里连续部分在积分中只需有界。整个展开也给出一致的偶次矩上界。

## 4. 还原局部乘积和度数

余下分母都整除 $`W_y\le H^{1/10}`$，末式由素数定理给出。可以把 $`\Phi`$ 换成 1。在 $`x/n\in[H^{-1},1-H^{-1}]`$ 上由正弦积分尾界 $`O(1/v)`$，误差一致为 $`O(H W_y/Q)`$。其余部分长 $`2/H`$，用常数界。在第 2 节的偶次矩中对每个因子用 $`\Phi-1`$，连续积分为 $`O_r(1/H)`$，第 3 节给出的相关和均值仍有界。

此时求和还原为 $`\prod_{p\le y}(1+g_p)`$。指数周期至多 $`W_y`$，乘积至多 $`W_y/\varphi(W_y)`$，改为完整周期的逐点误差 $`O(W_y^2/L)`$。这证明第一行和预测的有界性。对于 (2)，固定 $`z`$，展开两个乘积之差，每项含超出 $`y`$ 的素因子。取任意大且与指定模 $`W_z`$ 数据一致的偶数，让 $`H`$ 趋于无穷，第 3 节的同一有限估计即给 (2)。

最后，$`d`$ 的每个固定正整数次矩都有界。可用 [108 第 1 节](108-split-spectrum.md) 的新根估计，对 $`x,n+s_1-x,\ldots,n+s_k-x`$ 直接筛，互异移位按顺序加入，每个新根付 $`O_k(1)`$ 的平均局部损失，故 $`k`$ 阶下降阶乘矩为 $`O_k((2L/H)^k)`$。普通矩是这些矩的有限线性组合。在上面的内区间，每个合格移位对 $`\sqrt{n/H}(Du)_x`$ 贡献

```math
 \frac{\log(n+s-x)}{2L}=\log 2+O(h/H).
```

外区间的素数测度为 $`O(1/H)`$，每步贡献有界，用两倍阶数的度数矩及 Cauchy 即得 (1) 的余下结论。

## 5. 核验范围

[ArcDegree.lean](../lean/ArcDegree.lean) 在 [009](009-marks.md) 的环境严格通过，仅用标准三公理。BOC.ArcDegree.localProd、BOC.ArcDegree.regular 核验互斥乘积及其有限和，BOC.ArcDegree.exceptional 核验重合时保留一个因子的界，BOC.ArcDegree.degree 核验度数误差合并。其余为纸面推导。沿用的筛与主弧估计不需要第 109 篇的外部子群定理。

下一步检验是否有正比例的点同时满足 $`d(x)=0`$ 和预测严格为正，以及这对谱方差的影响。一阶矩的符号尚未确定。
