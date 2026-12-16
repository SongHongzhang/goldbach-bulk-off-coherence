# 445 · 一次系数在反射交叠处测到了什么

2026-12-16 · [题面](../README.md) · [Lean](../lean/HeightWagtail.lean)

沿用 [443](443-height-iora.md) 的单位向量 $`A=A_j,C=-\mathcal R A`$，以及 [442](442-height-stilt.md) 的 $`B=\sqrt{1-P},Q=1-B`$。记 $`u_i=\widehat F_j(\{i\}),v_i=-u_{n-i}`$。置 $`\eta=h/H`$，其中 $`H=\log n,h=1+\log H`$。估计对所有步长一致。

## 1. 每个位置独立指定相关

将 [444](444-height-sora.md) 的两份符号在位置 $`i`$ 的相关设为 $`tz_i`$，其中 $`|t|,|z_i|\le1`$。对应的期望是

```math
 U_z(t)=-\sum_S \widehat F_j(S)\widehat F_j(\mathcal R S)
             t^{|S|}\prod_{i\in S}z_i .
```

由 Cauchy 及 Parseval，幂系数绝对和至多一。由 442 式 (2)，两份线性近似量的相关为 $`td_z`$，其中 $`d_z=\sum_i z_i(BA)_i(BC)_i`$ 且 $`|d_z|\le1`$。不同位置的随机向量仍独立，各位置的三阶绝对矩界只用两份边际。平滑条带、平局和均方余项也只用各自边际。因此按 444 式 (1) 的证明，

```math
 |U_z(t)-(2/\pi)\arcsin(td_z)|\ll n^{-1/10}
```

且常数与整列 $`z`$ 无关。两边均为奇函数，减掉线性项后余项绝对值合计至多 $`2|t|^3`$。取 $`t=n^{-1/30}`$，除以 $`t`$，再按差值逐项取 $`z_i=\pm1`$，得到

```math
 \boxed{\sum_i |u_i v_i-(2/\pi)(BA)_i(BC)_i|\ll n^{-1/15}.} \qquad (1)
```

这个次序允许事后选取任何位置集合。

## 2. 单侧向量

还有 $`\|u-\sqrt{2/\pi}\,BA\|_2\ll n^{-1/20}`$。在 442 式 (2) 写 $`Z_A=\sum_i Z_i`$，其中各项独立居中，$`\mathbb E x_i Z_i=(BA)_i`$。用 $`m_i`$ 表示该位置三个系数绝对值之和，则 $`\sum m_i^2\ll1`$，$`\max m_i\ll H^2/\sqrt n`$，$`\mathbb E|Z_i|^k\ll m_i^k`$ 对 $`1\le k\le3`$ 成立。

取光滑单调函数 $`\psi`$，在 $`[-s,s]`$ 外等于符号函数，阶数 $`k`$ 的导数为 $`O_k(s^{-k})`$，$`s=n^{-1/10}`$。由 444 的条带和误差估计，$`f_j(y)`$ 与 $`\psi(Z_A)`$ 不等的概率为 $`O(s)`$。将差投影到正交系 $`x_i`$，由 Bessel 不等式损失至多 $`O(\sqrt s)`$ 的二范数。在 $`Z_A-Z_i`$ 处展开至一次，再用二阶导数将导数的期望换回全和，得

```math
 \mathbb E x_i\psi(Z_A)=(BA)_i\,\mathbb E\psi'(Z_A)+O(s^{-2}m_i^2).
```

余项二范数至多 $`O(s^{-2}\max m_i)`$。用 [440 第 3 节](440-height-pipit.md) 的逐项替换对 $`\psi'`$ 估计，与标准正态下的期望相差 $`O(s^{-4}\max m_i)`$。后者由密度在零点的值和 $`\int\psi'=2`$ 得 $`\sqrt{2/\pi}+O(s^2)`$。合并即得单侧界。

## 3. 三类位置

设 $`D,E`$ 分别为 $`A,C`$ 的支撑，$`W=D\cap E`$，$`U=D\cup E`$。用 $`1_S`$ 表示坐标投影。由 [107 式 (2)](107-marked-paths.md)，

```math
 \|1_U P1_U\|\ll\eta,\qquad \|1_W P1_W\|\ll\eta^2 .
```

事实上 $`U`$ 被四个单根条件覆盖，$`W`$ 被四个双根条件覆盖。每片平移或反射使第一素数成为变量 $`p\in[1,n]`$，另一条件为 $`m-p`$ 为高素数，$`m=n,n\pm2^j`$，两根零与 $`m`$ 不同。频率域对反射对称，平移只改相位。把覆盖拆成不交片后用 Cauchy 合并。$`2p=m`$ 仍是允许的位置，每种和数至多一个，原始坐标乘积为 $`O(H/n)`$。

由 [003](003-energy.md) 的双根上筛，$`|W|\ll nh/H^2`$，故 $`\|1_W A\|+\|1_W C\|\ll\sqrt\eta`$。由 $`0\le Q\le P`$，先经 $`Q^{1/2}`$ 分解，有

```math
 \|1_U QA\|\ll\eta,\qquad \|1_W QA\|\ll\eta^{3/2},\qquad
 \|QA\|\ll\sqrt\eta,
```

对 $`C`$ 同样成立。记 $`T(S)=(\pi/2)\sum_{i\in S}u_iv_i`$。将 (1) 中的 $`B=1-Q`$ 展开并用 Cauchy，得到

```math
 \begin{aligned}
 T(W)&=\langle A,C\rangle+O(\eta^2),\\ T(U\setminus W)&=-2\langle A,QC\rangle+O(\eta^2),\\ T(I\setminus U)&=\langle QA,QC\rangle+O(\eta^2).
 \end{aligned}\qquad (2)
```

首行的误差即使逐项取绝对值也满足同一界。第二行用全体位置上的两个一次交叉项扣除交叠部分。最后一行利用 $`U`$ 上两个修正量的乘积绝对和仅为 $`O(\eta^2)`$。全空位置本身只得 $`O(\eta)`$。

后两行合计的主项是 $`-\langle A,PC\rangle`$，因为 $`2Q-Q^2=P`$。下式对每个充分大偶数成立就足够，仍未证。

```math
 \boxed{\frac H L\sum_j \big(T_j(W_j)-\langle A_j,PC_j\rangle\big)
              \ge -1/2304.} \qquad (3)
```

这里下标恢复步长。由 [444 式 (3)](444-height-sora.md)，误差 $`O(H\eta^2)=o(1)`$ 可由余量支付。交叠保留了真实的有序配对。下一步改变主弧矩阵作用的区间，检验能否单从全空位置读出主弧。

Lean 核验逐位置乘积、事后选符号、线性提取和误差代数。平滑、筛、算子范数和渐近推导为纸面结果。
