# 哥德巴赫猜想的次弧余项下界

[English summary](#english-summary) · [官方命题](https://www.goldbach.tech/?lemma=L-goldbach-bulk-off-coherence) · [核验状态](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bulk-off-coherence) · [研究日志](#研究日志)

**2026-12-14 开题。原命题未证。** 本仓库公开追踪 `L-goldbach-bulk-off-coherence`。目标是对每个充分大的偶数控制一个带符号的积分。欢迎在 [Issues](https://github.com/SongHongzhang/goldbach-bulk-off-coherence/issues) 中提出估计、复核计算或指出反例。

## 要证明什么

设 $e(x)=\exp(2\pi i x)$。对每个偶数 $n\ge 4$，令 $P_n$ 为满足 $p\le n$ 且 $p^3>n$ 的所有素数 $p$ 组成的集合。定义

```math
S_n(t)=\sum_{p\in P_n}(\log p)e(pt).
```

令 $Q_n=\lfloor\log_2(n+2)\rfloor^2$。从 $[0,1]$ 去掉所有以既约分数 $a/q$ 为中心、半径 $Q_n/(qn)$ 的闭区间，得到次弧 $\mathfrak{m}_n$。这里 $1\le q\le Q_n$ 且 $0\le a\le q$。

二次幂移位的个数为 $L_n=\max(1,\lfloor\log_2(n)/2\rfloor)$。用它定义余弦平均与截断后的权重。

```math
K_n(t)=\frac{1}{L_n}\sum_{j=1}^{L_n}\cos(2\pi 2^j t).
```

```math
\tau_n=\frac{1}{2304(1+\log^2 n)},\qquad W_n(t)=\max(0,1-K_n(t)-\tau_n).
```

目标是找到一个阈值 $N$，使每个偶数 $n\ge N$ 都满足

```math
\Re\int_{\mathfrak{m}_n} W_n(t)S_n(t)^2 e(-nt)\,dt \ge -\frac{n}{1152}.
```

使用正部表示的依据见[已验收的逐点恒等式](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-ec12cb4558cf34f866ffdd89)。平方保留相位，取模平方会改变目标。

## 研究日志

- [045 · 负修正的充分条件与移位误差](./notes/045-bias-criterion.md)　控制被删移位的二阶矩，在剩余积分估计和负修正上界两个未证前提下得出严格余量。
- [044 · 主弧损失有界时奇异级数能有多大](./notes/044-prime-tail.md)　用有限区间配对和指数换权，在有界主弧损失条件下确定奇异级数上限的前两项。
- [043 · 缺失素因子随实零点变化](./notes/043-moving-prime.md)　用同一个指数矩控制截尾和边界，得到导子的最小奇素因子必须满足的条件。
- [042 · 缺少一个素因子时怎样选择和数](./notes/042-one-missing.md)　用二的幂调节分母截断，得到导子含 13 至 29 中某个素数时的实零点必要条件。
- [041 · 用等差数列平均检验中心修正](./notes/041-progression-mean.md)　保留小素数和导子的同余条件，从原积分的平均得到显式修正下界的必要性。
- [040 · 冻结不等式对偶实特征的限制](./notes/040-even-bias.md)　对导子含 2、3、5、7 或 11 的偶实特征，给出从冻结命题推出的实零点排除区间。
- [039 · 从实零点留数到中心偏差的符号](./notes/039-arc-residue.md)　算出可能的小导子实特征自配对，保留精确留数通过插值，列出条件性的中心修正。
- [038 · 移位只留弧外，中心单列可能的实零点](./notes/038-arc-exception.md)　先在算术偏差中删去极少移位，再作插值。给出中心例外自配对的系数。
- [037 · 同一本原特征在不同分母和移位上的权重](./notes/037-arc-lift.md)　用短区间平方和统一各次移位的能量，在移位平均中去掉导子奇数部分足够大的特征。
- [036 · 弧心的大导子与素数区间偏差](./notes/036-arc-list.md)　算出长分母下的主特征贡献，中心与移位共用一张本原特征表。
- [035 · 弧上两侧相位的二阶导数](./notes/035-arc-wings.md)　联合估计约分后的分母和离开弧心的距离，即使分母整除和数也能删去外段。
- [034 · 大分母上先合并分子相位](./notes/034-arc-sieve.md)　把分母和弧宽参数推到和数的 1/300 次幂，单列与和数有大公因子的分母。
- [033 · 四变量和在有理点附近的主项](./notes/033-rational-twist.md)　算出两种余因子权在任意固定对数幂分母上的弧积分，检验可只留补集。
- [032 · 两个素数和两个长余因子](./notes/032-four-factors.md)　把充分条件改写为四个变量都有固定正幂长度的和，允许在两个素数上只取区间指示。
- [031 · 从正实参数上的奇偶相关回到素数对](./notes/031-parity-transfer.md)　反射两端的除数，用有限个正实参数上的双侧符号估计给出原命题的充分条件。
- [030 · 逐个偶数的指数权与除数位置](./notes/030-exponential.md)　用两个除数的对数位置限制误差来源，得到正参数下的衰减界和零点的导数公式。
- [029 · 指定素因子与两个标记的位置](./notes/029-mark-density.md)　求出连续模型中短除数检验的消失范围和标记的联合密度，量化区间缩窄时的抵消。
- [028 · 指定短除数后的消去与最小素因子](./notes/028-divisor-test.md)　在整数两端加入独立的短除数检验，合用容斥次数，提高剩余数对的最小素因子下限。
- [027 · 两个标记的层数生成函数](./notes/027-marked-series.md)　在连续模型中算出整张整数格上的取值与两个一次矩，完全反相关仍符合平滑权等式。
- [026 · 平均乘积截点后的阶乘尾界](./notes/026-box-average.md)　先平均乘积截点，再取每个标记的绝对值，得到阶乘尾界与全部小素因子的联合约束。
- [025 · 从两端各提出一个大素数](./notes/025-two-marks.md)　利用分离的短除数权，在每侧保留一个大素数及一个不能为 1 的余因子。
- [024 · 把两个余因子合成一道二次式](./notes/024-collapse.md)　去掉两道平方根截点，证明零次和一次矩的逐和数消去，留下一个二次对数矩。
- [023 · 在双侧莫比乌斯和里删掉一段大乘积](./notes/023-hyperbola.md)　双侧取互补除数，保留频率平均，逐个和数消去一段大乘积。
- [022 · 单个偶数上的反射与最小平方误差](./notes/022-cyclic-split.md)　回到单个偶数，扣去约一半平方质量，证明允许各分母独立选择区间与移位时的最小平方误差公式。
- [021 · 倍数上的平均值与奇偶两项能量](./notes/021-shift-projection.md)　保留精确的中心截尾，用两种办法消掉交叉项，得到随模数一致的指数平均公式。
- [020 · 从冻结不等式到奇实特征的实零点](./notes/020-odd-bias.md)　推出一个带常数的必要条件，并定位假如出现一列过近的实零点，原不等式会在哪些倍数上失败。
- [019 · 素因子单纯形上的差分与奇偶反相关](./notes/019-shapes.md)　计算两种内积和端点一阶矩，构造满足固定层配对主项却没有素数对的非负模型。
- [018 · 留下一个自由素因子的逐偶数配对](./notes/018-layers-bv.md)　两种除数权都允许按余因子逐组取绝对误差，差权给出带正权的平方自由合数伙伴。
- [017 · 有符号偶数层的绝对尾界](./notes/017-absolute.md)　在两端同时控制素因子个数和最小素因子的尾部，并得到带符号权乘积为正的互素粗数对下界。
- [016 · 越过平方根的分布和两个偶数层的相关](./notes/016-paired.md)　将固定和数上一种除数权的模数范围推至 0.52 次幂，得到有符号偶数层合数对与素数对的逐和数比较。
- [015 · 素数反射下的平方根端点](./notes/015-endpoint.md)　按小素因子分组，在每个和数上控制莫比乌斯短除数和的绝对一阶矩，允许端点带宽超过任意固定对数幂。
- [014 · 配方的极限和固定和数上的奇偶消去](./notes/014-parity.md)　允许带刘维尔符号的一端用长除数和，证明一类偶数层合数权与素数权在指定检验下的差可以忽略。
- [013 · 每个偶数上的二因子与三因子计数](./notes/013-layers.md)　在线性系数的平方筛中保留两个补集，得到一类粗合数对超过原素数对计数的严格下界。
- [012 · 两个合数端的指数尾界](./notes/012-tails.md)　按频率之比汇总共振，证明在固定精度下，移位平均只需保留固定多层素因子数。
- [011 · 用非负合数权去掉两个对数因子](./notes/011-square.md)　Selberg 平方筛把剩余配对限制到没有小素因子的平方自由合数，Lean 核验了独立模型中的正交和消去。
- [010 · 同一个合数权与中心截断误差的最优常数](./notes/010-common.md)　给出中心单侧界的精确上极限和达到它的构造，移位平均可用同一个权。
- [009 · 把次弧系数转成稀疏的带符号合数对](./notes/009-marks.md)　两端分别调整素因子范围，保留原主弧。Lean 已核验整数权和逐项上界。
- [008 · 中心主弧能保留多少奇异级数](./notes/008-divisors.md)　纸面推导给出全部极限比例和必要的素数对下界，Lean 已核验有限集合比较。
- [007 · 小截断损失的显式上界](./notes/007-clip.md)　Lean 已证明第三项输入，仍需主弧比较和逐偶数的算术下界。
- [006 · 固定素数截断时的全圆系数和双向移位](./notes/006-circle.md)　Lean 已核验任意可测弧集上的未截断等式。
- [005 · 用两个有限和不等式消去换权假设](./notes/005-reduction.md)　Lean 已核验条件组合，列出三类尚需提供的输入。
- [004 · 主弧截尾在中心和移位上有什么区别](./notes/004-truncation.md)　纸面推导给出中心的单侧界、移位平均的渐近式和一个纯计数的充分条件。
- [003 · 对数权换成统一权重](./notes/003-energy.md)　逐个偶数的换权误差为 $o(n)$。主弧和大筛部分为纸面推导，有限和不等式已在 Lean 核验。
- [002 · 改动互补素数对，可以只破坏一个卷积系数](./notes/002-pair-model.md)　模型保留素数支撑，改变对数权。附[整数实验](./scripts/pair_model.py)。
- [001 · 原命题对 6 的倍数意味着什么](./notes/001-multiples-of-six.md)　纸面推导。若目标成立，每个充分大的 6 的倍数都有至少 $n/(4\log^2 n)$ 个有序素数表示。附[常数核算脚本](./scripts/order_bound.py)。
- [000 · 开题时的证据与缺口](./notes/000-baseline.md)　已验收的归约、缺少的估计和勘误来源。

每份研究记录标明假设、证据、未证步骤和下一项检验。纸面推导、有限样本、本地 Lean 核验与平台正式验收分别注明。计算记录应附参数与复现方法。错误更正会保留原记录的链接。

## English summary

This project studies a one-sided bound for a signed minor-arc coefficient in the binary Goldbach problem. The bound must hold separately for every sufficiently large even target. We track reductions, unsuccessful approaches, reproducible experiments and Lean verification. The full statement remains open at the time of the initial entry. The work is AI-assisted.
