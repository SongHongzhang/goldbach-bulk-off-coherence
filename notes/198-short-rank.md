# 198 · 用短除数和构造单个二进局部值

2026-12-16 · [题面](../README.md) · [外幂合并](197-place-union.md) · [Lean](../lean/ShortRank.lean)

[197](197-place-union.md) 给不同素数处分配共用坐标。这次把所有记录合到一个二进矩阵，方向通过补位给出。取一个固定的正尺度就能读出目标。输入可以是模数不超过平方根乘对数幂的一批等差数列指示函数的**线性和**。

## 1. 平方因子的线性修正

用 197 的 $`S,H,X,r_w,b_n`$，令 $`s=|S|,\ Y=\lceil H^3\rceil`$。对 $`m=w-p`$，其中 $`p\in S`$，$`w`$ 取中心或移位，定义

```math
 a(m)=\sum_{\substack{e\le Y,\ d\ge1\\(de)^2\le m}}\mu(e)\mathbf1_{de^2\mid m}.
 \qquad (1)
```

约定各除数为正。每项只查 $`p\equiv w\bmod de^2`$ 和 $`p\le w-(de)^2`$，且 $`de^2\le Y\sqrt n`$。令 $`R_w`$ 为对角阵 $`\mathrm{diag}(a(w-p))_{p\in S}`$ 的模 2 秩。则对所有这些和数一致有

```math
 R_w=r_w+O(n/H^3).\qquad (2)
```

先去掉 $`e\le Y`$ 的限制。把 $`m`$ 的每一种分解 $`m=uv,\ u\le v`$ 加权 $`\sum_{e\mid(u,v)}\mu(e)`$。代入 $`u=de`$ 正好得到未截断的 (1)。因此它计数互素的无序分解。$`m>1`$ 时，把每个素数的全部幂次独立放在两边之一，交换无固定点，故总数为 $`2^{\omega(m)-1}`$。这仅在 $`m`$ 是素数幂时为奇数。

高次素数幂只有 $`O(\sqrt n\,H)`$ 个。截断改变的坐标数至多为

```math
 \sum_{Y< e\le\sqrt n}\left\lfloor n/e^2\right\rfloor\ll n/Y.
```

一个坐标无论改变多少，秩至多改变 1，故得 (2)。若需要把模数严格限制到 $`\sqrt n`$，可先排除被某个 $`\ell^2,\ \ell\le Y`$ 整除的坐标，令这些位置为零。在其余坐标只用 $`\sum_{d^2\le m}\mathbf1_{d\mid m}`$。除至多 $`O(n/Y)`$ 个含大平方的整数外，保留下来的数都平方自由，上述分解计数不变。这个版本需额外的共同筛选，(1) 则保持线性。

## 2. 一个矩阵、一个尺度、一个方向

令 $`U`$ 为移位集合，$`N=|U|`$。取整数矩阵 $`Z`$，对每个 $`(v,p)\in U\times S`$ 将下列两个行向量直和，所有行使用互不相交的列，

```math
 \big(a(n-p),2\big),\qquad \big(1+a(v-p),2\big).
```

它的有理秩恒为 $`2Ns`$，模 2 秩为

```math
 K=Ns+NR_n-\sum_{v\in U}R_v.
```

每个行块的非零 Smith 因子为 1 或 2，恰有 $`K`$ 个 1。按 [OpenAI 12 月 14 日稿的矩阵公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L257-L265)，两点距离取 1，写 $`u=2^{-\lambda}`$，局部值的指数为

```math
 L_u(Z)=K+(2Ns-K)u=(1+u)Ns+(1-u)\left(NR_n-\sum_{v\in U}R_v\right).
```

故在 $`u=1/2`$ 时，由 (2) 和 [197 式 (3)](197-place-union.md) 得

```math
 \frac{J(n)}n=\frac{2H^2}{nN}\left(L_{1/2}(Z)-\frac32 Ns\right)-b_n+o(1).
```

**只需下界。** 对某个固定 $`\eta>0`$，逐个充分大的偶数证明下列任一等价条件即够，

```math
 \begin{aligned}
 L_{1/2}(Z)&\ge\tfrac32 Ns+\frac{nN}{2H^2}(b_n-1/1152+\eta),\\[2pt]
 K&\ge Ns+\frac{nN}{H^2}(b_n-1/1152+\eta).
 \end{aligned}\qquad (3)
```

输入不要求知道互补数的素性。要去掉原坐标 $`p`$ 的素性要求，也可以遍历整个整数区间，把中心和移位项 $`a(w-p)`$ 都替换成 $`a(p)a(w-p)`$，补位行在乘积外加 1。每个和数的错误坐标至多翻倍，基准 $`s`$ 要相应改成整数区间长度。

## 3. 为什么用行向量

若把每个 $`(c,2)`$ 换成对称块 $`\left(\begin{smallmatrix}c&2\\2&0\end{smallmatrix}\right)`$，奇偶两种 Smith 因子分别为 $`(1,4)`$ 与 $`(2,2)`$。每个块的赋值总和都为 2。局部值指数在两种情形的差是 $`(1-u)^2`$，在 $`u=1`$ 附近的一阶信息全部消失。行向量保留了线性差 $`1-u`$。

即使如此，直接用[同时比较定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L239) 仍不足。$`\lambda=1`$ 时，唯一可能非零的损失 $`\log(2Ns/L_{1/2})`$ 至多为 $`\log 2`$。高度上界至少为 $`\tfrac12\log(8Ns)`$，因为每行都含 2。即使改用最小非零满阶子式的绝对值，每个块直接选第二列就已有 $`2^{2Ns}`$ 的子式，单取这组列只得到 $`K\ge0`$，仍需独立找出低赋值子式。

按素数定理，$`Ns\asymp n`$，(3) 的固定余量只有 $`\asymp n/H`$。下一步尝试只在移位一侧压缩补位用的列，并对碰撞作单向扣除。若能把基准降到固定余量的量级，就可以改测固定比例的秩差。

[ShortRank.lean](../lean/ShortRank.lean) 按 [009](009-marks.md) 环境严格通过 9 条声明，仅用标准三公理。内容包括素数幂的奇偶判别、除数端点与模数界、对角秩、补位及两种局部值的代数比较。分解计数、Smith 归并、解析误差及 (3) 的应用仍为纸面推导。尚未得到 (3) 的逐点下界。
