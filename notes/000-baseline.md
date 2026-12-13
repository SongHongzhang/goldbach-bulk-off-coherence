# 000 · 开题时的证据与缺口

2026-12-14 · [返回题面](../README.md) · [平台登记的三条归约](https://www.goldbach.tech/api/task?lemma=L-goldbach-bulk-off-coherence)

[官方命题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bulk-off-coherence) 的 statement_sha256 为 `66630258586f187fb61a264f8782c0521b8dd9984eebc0151b782eaa74a0eca8`。以下是对既有社区成果的整理。

## 这一步解决什么

记 $`J_n(v)`$ 为题面中把 $`W_n`$ 替换成实权 $`v`$ 的积分实部。令 $`s_n=\min(\tau_n,1-K_n)`$，于是 $`1-K_n=s_n+W_n`$。社区已经证明 $`|J_n(s_n)|\le n/1152`$。若能证明本题，就得到充分大偶数上的 $`J_n(1-K_n)\ge -n/576`$。继续推出上一级固定预算下界还需要独立的移频平均估计。

[小项上界](https://www.goldbach.tech/?lemma=L-goldbach-bulk-clipped-defect-cap) · [合成定理](https://www.goldbach.tech/?lemma=L-goldbach-bulk-off-coherence-transfer) · [独立的移频目标](https://www.goldbach.tech/?lemma=L-goldbach-bulk-binary-packet)

## 三条已有归约

| 路线 | 平台已核验 | 仍需证明 |
| --- | --- | --- |
| 保留三角权 $`1-K_n`$ | [截断误差至多](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-d0704b2852f060dbae134551) $`n/11520`$ | [带符号下界](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-9f1be57250cb12a50413b978) $`-9n/11520`$ |
| 改用冯·曼戈尔特权 | [换权前后指数和之差的平方积分至多](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-8ec2f43008deb808ea74b10c) $`n^{2/3}`$ | [共振带能量上界](https://www.goldbach.tech/?lemma=L-goldbach-packet-mangoldt-resonant-energy) $`n/640`$ 与[截平后实部下界](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-817b293c4e99171e74127c97) $`-n/23040`$ |
| 改写为正部 | [裁剪余项等于正部](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-ec12cb4558cf34f866ffdd89) | [原来的逐偶数估计](https://www.goldbach.tech/api/v1/tasks/L-goldbach-cut-c1ee253ba10fa2e0fe11b059) |

核验的是各条归约及表中的部分输入。三条路线可以分别考察。固定预算命题的[零密度例外集结果](https://www.goldbach.tech/?lemma=L-goldbach-bulk-signed-exception-density)允许稀疏例外，也没有直接给出本题所需的加权下界。

## 首先值得检验的问题

- 移位后保持原来的素数截断、弧集和权不变。能否直接控制原系数与二次幂移位平均之差，保留共同的振荡？
- 如果某个方法只使用能量或平均值，能否构造满足同样输入、在单个目标频率上失效的模型？这样的模型只能排除该方法，除非它还满足原题全部算术条件。
- 数值复核先在小规模与直接求和比对，特别核对傅里叶变换的符号和弧端点。[社区勘误后的样本记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5445#discussioncomment-20131984)说明了这个检查的重要性。
