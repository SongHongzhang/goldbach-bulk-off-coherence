# 174 · 粗数比较会多算多少配对

2026-12-15 · [题面](../README.md) · [上篇](173-supply.md) · [Lean](../lean/RoughPair.lean)

能否把素数换成筛到接近平方根的整数？下面控制这一步引入的误差。比较列本身的下界仍待证明。

## 1. 保留符号

对充分大的偶数 $`n`$，令 $`H=\log n,\ h=\log H,\ k=\log h,\ t=\log k`$，固定它的全部截点。对 $`0\le\delta\le1/10`$ 写

```math
 I=[n/H^5,n],\quad z=n^{1/2-\delta},\quad
 C(x)=H\,\mathbf1_{x\in I,\ p\mid x\Rightarrow p\ge z},\quad
 P(x)=H\,\mathbf1_{x\in I,\ x\ {\rm prime}},\quad T=C-P .
```

整除条件中的 $`p`$ 遍历素数。对正整数上的加法卷积记 $`F_v(f,g)=(f*g)(v)/n`$。以 $`R_n(v)`$ 表示题面素数范围与对数权的有序配对和。对所有偶数 $`|v-n|\le\sqrt n`$，下面证明

```math
 -O(H^{-3})\ \le\ E_v:=F_v(C,C)-R_n(v)/n
 \ \le\ 8b(\delta)\mathfrak S(v)+O(h^4/H),\qquad
 b(\delta)=\log\frac{1+2\delta}{1-2\delta}.
 \qquad (1)
```

还给出全范围的简便上界 $`E_v\ll(\delta+1/H)v/\varphi(v)+h^2/H`$。式 (1) 给出较清楚的首项，$`8b=32\delta+O(\delta^3)`$。这里给的是上界，未证明常数最优。

在 $`I`$ 内提高对数权只使配对增大。两端之一小于左端点至多损失 $`2H^2(n/H^5+1)/n`$。由 [003 第 2 节](003-energy.md)，区间内换权的代价至多 $`O(h^2/H)`$，因为每项至多改变 $`10Hh`$。这就证明下界，并把上界归结为

```math
 0\le F_v(C,C)-F_v(P,P)
 =2F_v(T,C)-F_v(T,T)\le 2F_v(T,C).
 \qquad (2)
```

## 2. 固定小因子

因 $`z^3>n`$，$`T`$ 的支撑恰为 $`I`$ 内的 $`pq`$，其中 $`z\le p\le q`$ 且两者为素数。允许相等，平方项总计至多 $`\sqrt n`$ 个。若 $`p\mid v`$，必有 $`p\mid v-pq`$，粗数条件本身不能排除它。但这样的 $`p`$ 至多两个，全部相应 $`q`$ 至多 $`2n^{3/5}`$ 个。

对每个 $`p\le\sqrt n`$ 考察 $`q\le X=n/p`$。筛到 $`X^{1/16}`$，因 $`p,q`$ 都更大，模每个筛素数 $`\ell`$ 必须避开 $`0,v/p`$，第二项按模逆理解。恰在 $`\ell\mid v`$ 时二者相同。按 003 同节的大筛证明，保留完整欧拉乘积即得 $`O(Xv/(\varphi(v)H^2))`$ 个，常数与 $`p`$ 无关。因 $`p`$ 每个二进段的倒数和为 $`O(1/H)`$，总计 $`O(\delta+1/H)`$。结合 (2) 得简便界。所有边界限制都只向外放宽。

## 3. 先把两个因子合成一列

为了看清首项，将 $`[z^2,n]`$ 中两个因子均不小于 $`z`$ 的半素数不重复地组成集合 $`\mathcal T`$。这是对 $`T`$ 的放宽。记 $`N=|\mathcal T|`$，则

```math
 N=\frac nH\int_{1/2-\delta}^{1/2}\frac{du}{u(1-u)}
       +O(n/H^2)=\frac nH b(\delta)+O(n/H^2).
```

按较小因子求和。$`\pi(n/p)=n/(p\log(n/p))+O(n/(pH^2))`$，减去小于 $`p`$ 的素数只需 $`O(\pi(\sqrt n)^2)`$，再按素数定理分部求和即可，闭端点至多影响 $`O(n^{3/5})`$ 项。

对固定 $`A,j>0`$，取足够大的 $`B`$，有

```math
 \sum_{d\le\sqrt n/H^B}\tau(d)^j
 \max_{(a,d)=1}\left|
 \#\{x\in\mathcal T:x\equiv a\bmod d\}-N/\varphi(d)
 \right|\ll_{A,j} nH^{-A}. \qquad (3)
```

说明相对 [013 第 5 节](013-layers.md) 的变化。先用有序两素数对，除以二后补半份平方。单个模数至多 $`\sqrt n`$ 个平方，故取大 $`B`$ 就足够。按公比 $`1+H^{-K}`$ 分盒，在 $`z`$ 截断，唯一曲边是 $`pq=n`$。横跨曲边的盒所含乘积都在长度 $`O(nH^{-K})`$ 的区间内，重数至多二，用区间长度除以模数再加一即可。无需沿 $`p=q`$ 分盒。

对完整小盒，主特征与 $`N/\varphi(d)`$ 的差来自不互素项。每个模数只有至多一个不小于 $`z`$ 的素因子，故全列此项至多 $`O(n^{3/5}/\varphi(d))`$。非主特征部分写 $`d=rl`$，其中 $`r`$ 为导子。若 $`1<r\le H^M`$，用 Siegel–Walfisz 估计任一素数和，去掉整除 $`l`$ 的素数代价至多一。对更大导子，设盒中变量尺度为 $`U,V`$。由[乘法大筛第 14.1 节](https://people.math.harvard.edu/~landesman/assets/analytic-number-theory-notes.pdf#page=89)及 Cauchy，固定 $`l`$，对 $`R<r\le 2R`$ 的无除数权贡献至多

```math
 \ll\frac1{\varphi(l)}
 \left(\frac nR+\frac n{\sqrt U}+\frac n{\sqrt V}+R\sqrt n\right).
```

这里 $`UV\ll n,\ U,V\gg n^{2/5}`$。依次选 $`K,M,B`$，可以吸收所有盒数和对数损失。最后用 Cauchy 与单模平凡界 $`O(n/\varphi(d))`$ 加入固定除数幂，方法同 [011 第 3.3 节](011-square.md)。这就证明 (3)。

## 4. 只筛另一端

用 011 的非负平方筛权 $`V`$ 估计 $`y=v-x`$，其中 $`x\in\mathcal T`$。取 $`Y=H^{100}`$，$`D=n^{1/4}\exp(-h^3)`$，$`W=\prod_{p\le Y}p`$，$`Z=W/\varphi(W)`$。令

```math
 G=\sum_{\substack{d\le D\\(d,W)=1}}\frac{\mu^2(d)}{\varphi(d)},\qquad
 V(y)=\mathbf1_{(y,W)=1}
 \left(\frac1G\sum_{\substack{d\le D\\(d,W)=1}}
 \mu^2(d)\prod_{p\mid d}\frac{1-p\mathbf1_{p\mid y}}{p-1}\right)^2 .
```

因 $`D<z`$，所有目标 $`y`$ 上此权为 1。其余整数包括负数上也非负。只需对 $`x`$ 满足 $`(x,v)=1`$ 的部分求和，其他 $`x`$ 至多 $`O(n^{3/5})`$ 个，直接按原指示函数计。

沿用 011 第 3 节的计算。小素数用不低于 $`\lceil h\rceil`$ 的最小偶数阶容斥上界，模数与平方展开合并后至多 $`D^2\exp(O(h^2))\le\sqrt n/H^B`$。合并系数为固定除数幂以内。与 $`v`$ 不互素的模数没有贡献，其余模数用 (3)。从 (3) 中删去 $`(x,v)>1`$ 的项也合法。先撇开可能的 $`x=v`$。其余每个被删项满足 $`v-x\ne0`$，求和只损失 $`n^{o(1)}`$ 个除数权。点 $`x=v`$ 即使出现，对所有模数合计至多 $`n^{1/2+o(1)}`$。

因而主项的局部整除概率正是 $`\mathbf1_{p\nmid v}/(p-1)`$。小素数存活率为 $`\mathfrak S_W(v)/Z`$，这里 $`\mathfrak S_W`$ 表示奇异级数截至 $`Y`$ 的乘积。大素数将上述概率换为 $`1/p`$，按 011 第 3.3 节只损失 $`O(H^4/Y)`$ 的密度，独立平方均值为 $`1/G`$。由该文第 2 节 $`G=\log D/Z+O(h^2)`$，得

```math
 F_v(T,C)\le\frac{H^2 N}{n}\frac{\mathfrak S_W(v)}{ZG}
       +O(H^{-2})\le 4b(\delta)\mathfrak S(v)+O(h^4/H).
```

最后使用 $`\mathfrak S(v)\ll h`$、$`\mathfrak S_W(v)=\mathfrak S(v)(1+O(H/Y))`$。代回 (2) 得 (1)。

## 5. 中心截尾可以支付多少

记 $`A`$ 为题面的双向移位平均，$`B(f,g)=F_n(f,g)-AF_v(f,g)`$。取 $`\epsilon=1/1152`$，$`\Delta=\mathfrak S(n)-M_n(n)/n`$。由 [004](004-truncation.md)、[163 第 1 节](163-ap-gain.md) 中不依赖 GRH 的主弧估计和 [007](007-clip.md)，

```math
 \begin{aligned}
 J(n)/n&=G_C+\Delta-E_n+AE_v+O(1/h),\\[2pt]
 G_C&=B(C,C)-\mathfrak S(n)+A\mathfrak S .
 \end{aligned}
```

简便界与 $`A(v/\varphi(v))\ll1`$ 给出 $`-O(H^{-3})\le AE_v\ll\delta+h^2/H`$。传回下界只用左侧。

假设对某个固定 $`\eta>0`$，充分大的每个偶数上有 **尚未证明** 的 $`G_C\ge-\epsilon+\eta`$。则取任意固定 $`a<1`$，

```math
 0\le\delta\le\frac{\eta k}{64e^\gamma h(t-a)}
 \quad\Longrightarrow\quad J(n)/n\ge-\epsilon .
 \qquad (4)
```

确实，固定 $`a<c<1`$。若 $`n/\varphi(n)\ge 2e^\gamma h(t-c)/k`$，由 [044 式 (2)](044-prime-tail.md) 得 $`\Delta\ge k^2`$，而 $`E_n\ll k/t+1`$。否则用 $`\mathfrak S(n)\le n/\varphi(n)`$、$`\Delta\ge-O(t/k)`$ 和 (1)，有

```math
 E_n-\Delta\le\eta\frac{t-c}{t-a}+O(h\delta^3+h^4/H+t/k).
```

误差连同 $`1/h`$ 都是 $`o(1/t)`$，故仍有余量。这尤其允许 $`\delta=o(k/(h\log k))`$。如果只有 $`B(C,C)-M_n(n)/n+A\mathfrak S\ge-\epsilon+\eta`$，则上式已含 $`\Delta`$，同一论证直接可用的是 $`\delta=o(1/h)`$。

反过来，若 $`\delta=o(1/h)`$，则 $`G_C`$ 与真实素数的完整基准差一致为 $`o(1)`$。因此换成粗数没有自动给出所需下界。与 [011](011-square.md)、[012](012-tails.md) 及 [016](016-paired.md) 一样，困难在于指定和数上的相关。下一步检验在 $`\Delta`$ 很小时，真实新增量能否达到 $`\delta\,n/\varphi(n)`$ 的量级。

## 6. 核验范围

[RoughPair.lean](../lean/RoughPair.lean) 以 Lean 4.36.0 和 [009](009-marks.md) 的 Mathlib 核验。`BOC.RoughPair.two` 用最小素因子给出合数的双素数分解，`residue` 处理整除关系，`envelope` 核验 (2)，`signed` 在任意正权平均下保留移位符号，`split` 和 `transfer` 核验截尾分情况与下界合并。公理限于标准三项。

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false lean/RoughPair.lean
```

筛法、分布估计、主弧和极限仍为纸面推导。原命题未证。
