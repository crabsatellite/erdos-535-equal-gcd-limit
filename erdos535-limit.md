# Erdős 1964 年式 (8) 的极限与最优向日葵底数

**摘要。** 固定整数 $r\ge3$。在 $\{1,\ldots,N\}$ 的子集里，禁止选出 $r$ 个两两最大公约数全相同的不同整数。令 $F_r(N)$ 为满足此限制的子集的最大大小。用 $M_r(k)$ 表示任意底集上不含 $r$ 瓣向日葵的 $k$ 元集合族的最大大小，令 $b_r=\sup_{k\ge1}M_r(k)^{1/k}$。则

$$
\lim_{N\to\infty}\frac{\log F_r(N)\,\log\log N}{\log N}=\log b_r.
$$

Abbott 在 1966 年已给出达到右端的下极限。上界采用 Erdős 的大小素数分解和素数幂层编码，选取分界使小素数估值向量的计数在主尺度上消失。OpenAI 的固定瓣数向日葵定理给出 $b_r<\infty$。这就回答了 Erdős 第 646 页式 (8) 的存在性，并将其值刻画为一个组合极值常数。[Erdős 原文，第 646 页](https://users.renyi.hu/~p_erdos/1964-10.pdf#page=3) · [Abbott，式 (7)，第 159–160 页](https://doi.org/10.4153/CMB-1966-019-1) · [OpenAI，定理 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf#page=1)

## 1. 问题与极值

所有对数均为自然对数，$N$ 经过正整数。互异集合 $A_1,\ldots,A_r$ 构成向日葵，是指存在同一集合 $K$，使每一对 $i<j$ 都有 $A_i\cap A_j=K$。允许 $K=\varnothing$。相应的整数条件是存在同一正整数 $d$，使每一对 $i<j$ 都有 $\gcd(a_i,a_j)=d$。整数的素因子允许有重数，$d$ 也可等于 $1$。Erdős 用 $f_r(N)$ 表示保证出现这种 $r$ 个数的最小族大小，故 $f_r(N)=F_r(N)+1$。第 645–646 页的式 (7) 讨论指数上界，紧接的式 (8) 单独问归一化对数的极限，并提出能否求出它的值。[Erdős，第 644–646 页](https://users.renyi.hu/~p_erdos/1964-10.pdf)

令 $M_r(0)=1$。对 $k\ge1$，一个无花族至少可以含一个 $k$ 元集。经典 Erdős–Rado 界给出 $M_r(k)\le k!(r-1)^k$，故所有可实现的大小组成有界非空整数集，有最大元。达到它的有限族的并集也有限，至多有 $kM_r(k)$ 个元素。若原来的各集大小至多为 $k$，给每个集添入只属于它的不同新元素直到恰有 $k$ 个元素，所有不同成员的两两交保持原样。因此在互异成员的约定下，大小至多 $k$ 的强迫阈值也恰为 $M_r(k)+1$。[Erdős–Rado，*Intersection theorems for systems of sets*](https://doi.org/10.1112/jlms/s1-35.1.85) · [OpenAI，第 1 页](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf#page=1)

**定理。** 对每个固定 $r\ge3$，上述极限存在且等于 $\log b_r$，其中 $r-1\le b_r<\infty$。等价地，

$$
F_r(N)=\exp\!\left((\log b_r+o(1))\frac{\log N}{\log\log N}\right).
$$

这里 $M_r(1)=r-1$，因为任意 $r$ 个不同单元素集两两不交。有限性来自 OpenAI 定理 1.1 所给的一个只依赖 $r$ 的 $B_r$，对每个 $k\ge1$ 有 $M_r(k)\le B_r^k$。下文只用到该定理的定性结论。定义中的上确界无需由某个有限的 $k$ 取得。[OpenAI，定理 1.1 及紧随其后的最优底数定义](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf#page=1)

## 2. 上界

记 $L=\log N$，$\ell=\log L$，$T=L/\ell$。取 $N$ 充分大，令

$$
y=L/\ell^3,\qquad J=\left\lfloor L/\log y\right\rfloor .
$$

取一个有 $F_r(N)$ 个成员的合乎条件的整数族，按所有素数 $p\le y$ 的估值向量 $(v_p(n))_{p\le y}$ 分层。每个坐标在 $0$ 与 $\lfloor L/\log 2\rfloor$ 之间，故非空层数 $Q$ 满足

$$
\log Q\le \pi(y)\log(1+\lfloor L/\log 2\rfloor)
        \le y\,O(\ell)=O(L/\ell^2)=o(T).
$$

在固定层内写 $n=s h$，其中 $s=\prod_{p\le y}p^{v_p(n)}$ 已固定。用集合

$$
D(h)=\{(p,j):p>y\text{ 为素数},\ 1\le j\le v_p(h)\}
$$

记录 $h$。唯一分解保证这一编码在层内单射。每个素数所给的是一个初段，故 $D(h)\cap D(h')=D(\gcd(h,h'))$。又有 $\gcd(sh,sh')=s\gcd(h,h')$，所以层内若有 $r$ 个集合构成向日葵，原族中对应的 $r$ 个**不同**整数便有相同的两两最大公约数。这个论证也适用于 $h=1$，对应空集。[Sunder、Kumrawat、Cheri，§§2、4](https://hrishis18.github.io/gcd-sunflower-paper/gcd_sunflower_obstruction.pdf?v=20260428)

每个 $h$ 的素因子均大于 $y$。计重数的 $\Omega(h)=\sum_{p>y}v_p(h)$ 等于 $|D(h)|$，而 $\Omega(h)\log y\le\log h\le L$。按 $j=\Omega(h)$ 再分层，每个 $j$ 层至多含 $M_r(j)$ 个成员。于是

$$
F_r(N)\le Q\sum_{j=0}^{J}M_r(j)
        \le Q(J+1)b_r^J.
$$

由 $\log y=\ell-3\log\ell$ 可知 $J/T\to1$，且 $\log(J+1)=O(\ell)=o(T)$。取对数并除以 $T$ 即得

$$
\limsup_{N\to\infty}\frac{\log F_r(N)}T\le\log b_r .
$$

## 3. Abbott 的下界

固定 $k\ge1$，取达到 $M=M_r(k)$ 的 $k$ 元族 $\mathcal A$，将其并集标为 $[m]$。固定 $0<\varepsilon<1$，令 $t=\lfloor(1-\varepsilon)T/k\rfloor$。对充分大的 $N$ 有 $t\ge1$。将前 $mt$ 个素数分为 $t$ 个互不相交的块，每块 $m$ 个，记第 $i$ 块的素数为 $p_{i,1},\ldots,p_{i,m}$。把每个有序选择 $(A_1,\ldots,A_t)\in\mathcal A^t$ 映为

$$
n(A_1,\ldots,A_t)=\prod_{i=1}^t\prod_{a\in A_i}p_{i,a}.
$$

这些平方自由整数由唯一分解彼此区别，共有 $M^t$ 个。这是 Abbott 式 (7) 的构造。[Abbott，第 159–160 页](https://doi.org/10.4153/CMB-1966-019-1)

设其中 $r$ 个互异整数的两两最大公约数全相同。固定第 $i$ 块，令 $B_1,\ldots,B_r$ 为这 $r$ 个选择在该块的分量。共同最大公约数在该块的素因子给出同一集合 $K_i$，且 $B_u\cap B_v=K_i$ 对所有 $u<v$ 成立。若有 $B_u=B_v$，则 $K_i=B_u$，其余每个 $B_w$ 都包含 $B_u$。各集大小同为 $k$，所以它们全部相等。若没有重复，$B_1,\ldots,B_r$ 便构成 $\mathcal A$ 内禁止的向日葵。故每一块的分量只能全部相等，推出 $r$ 个整数完全相同，矛盾。[Abbott，定理 1 与式 (7)](https://doi.org/10.4153/CMB-1966-019-1)

还须保证所有这些整数都落在 $[N]$。记 $p_s$ 为第 $s$ 个素数。只需切比雪夫下界 $\pi(x)\gg x/\log x$，它给出 $p_s\ll s\log(2s)$。具体地，在下界中取 $x=C s\log(2s)$，对充分大的绝对常数 $C$ 即有 $\pi(x)\ge s$。因 $m,k,\varepsilon$ 已固定，$mt=O(T)$，故 $p_{mt}=O(T\log T)=O(L)$。每个构造整数恰有 $kt$ 个素因子，因而

$$
\log n\le kt\log p_{mt}
       \le (1-\varepsilon)\frac{L}{\ell}(\ell+O(1))\le L
$$

对一切充分大的 $N$ 成立。经典的显式第 $s$ 个素数上界也足够，素数定理中渐近等价的首项常数未参与计算。故 $F_r(N)\ge M^t$。先令 $N\to\infty$，用 $t/T\to(1-\varepsilon)/k$，再令 $\varepsilon\downarrow0$，得到

$$
\liminf_{N\to\infty}\frac{\log F_r(N)}T\ge \frac{\log M_r(k)}{k}.
$$

对所有固定 $k\ge1$ 取上确界，右端成为 $\log b_r$。合并第 2 节即得定理。又因 $F_r(N)\ge1$，有 $0\le\log f_r(N)-\log F_r(N)\le\log2$，而 $T\to\infty$，故 Erdős 原阈值的式 (8) 有同一极限。$\square$

## 4. 常数的含义

Abbott 的定理 1 给出 $M_r(k+h)\ge M_r(k)M_r(h)$。把两个最优族的底集取成不交，对两族各取一员作并即可；若合并后有花，在每个底集上的投影都满足第 3 节的等大集合判别，两边都只能是常值，与花瓣互异矛盾。对 $\log M_r(k)$ 应用超可加数列引理便得 $b_r=\lim_{k\to\infty}M_r(k)^{1/k}$。这个组合极限与第 1 节的上确界描述均已有文献。结合上面的整数定理，式 (8) 的值被完全约化为这个最优底数。精确数值或随 $r$ 的显式公式仍未由此确定。[Abbott，定理 1](https://doi.org/10.4153/CMB-1966-019-1) · [OpenAI，第 34–35 页](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf#page=34)

Erdős 第 644 页还提到集合强迫阈值 $g(k,r)$ 的 $k$ 次方根的极限。按互异集合的约定，第 1 节的补点论证给出 $g(k,r)=M_r(k)+1$。即使容许在带指标的列表里重复集合，并以互异指标选花，也有 $M_r(k)\le g(k,r)-1\le(r-1)M_r(k)$，因为同一集合出现 $r$ 次就已成花，去重后至多剩 $M_r(k)$ 个集合。这两种约定都给出 $\lim_k g(k,r)^{1/k}=b_r$。[Erdős，第 644 页](https://users.renyi.hu/~p_erdos/1964-10.pdf#page=1)

上述推导在扩展实数中甚至不依赖指数型向日葵上界。若 $\sup_k k^{-1}\log M_r(k)=+\infty$，Abbott 的逐 $k$ 下界已经迫使整数序列的下极限为 $+\infty$。2026 年定理排除了这一情形。

## 5. 文献与优先权

截至 2026 年 12 月 3 日，可将已有内容定位到下列具体陈述。

| 来源 | 与本定理的对应 |
| --- | --- |
| Erdős，1964 | 第 646 页在式 (7) 后提示按 $\log N$ 切分素因子，随后单列式 (8) 的极限问题。提出问题和素因子分解思路的优先权归 Erdős。[原文](https://users.renyi.hu/~p_erdos/1964-10.pdf#page=3) |
| Abbott，1965 年博士论文 §4.3，第 55 页 | 在三瓣情形，他写下若 $\varphi(\ell,3)<c^\ell$，则 $f(n)<c^{\log n/\log\log n}$，两处使用同一 $c$。该页未写此推论的证明。按其字面应用于每个 $c>b_3$，便包含三瓣情形的尖锐上极限。该页对一般瓣数另述下界。[博士论文扫描，第 55 页，PDF 第 129 页](https://archive.org/download/Abbott1965/Abbott1965.pdf#page=129) |
| Abbott，1966 | 定理 1 证明均匀极值超乘性。式 (7) 及其证明将任意固定均匀度的最优族提升到整数族，已给出第 3 节的完整下极限。期刊版第 159 页提到的条件性上界使用未指定的底数 $c_2$。结合博士论文和后来证明的有限性，$r=3$ 的双边结论已是这些陈述的推论。[发表于 *Canadian Mathematical Bulletin* 的原文](https://doi.org/10.4153/CMB-1966-019-1) |
| Gardner，1967；Abbott–Hanson，1970 | Gardner 的定理 2.2.4 讨论组合底数极限，并记载 Erdős 致 Abbott 的通信。Gardner 的式 (3.1.2) 重述整数下界。Abbott–Hanson 的 $N^{1/2+\varepsilon}$ 上界见 Erdős 1973 年 §4 的转述，本次只核到 1970 年原刊的书目页。[Gardner 学位论文](https://hdl.handle.net/20.500.14783/2180) · [Abbott–Hanson 原刊](https://doi.org/10.1112/blms/2.3.324) · [Erdős 1973，第 123 页](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=7) |
| McKenna，2005；Sunder、Kumrawat、Cheri，2026 年 4 月 | 前者在整数因子格上讨论向日葵及计重数的秩。后者的 §§2、4 明写素数幂层编码，取分界 $\log N$，其小素数部分的对数损失为 $O(T)$。第 2 节沿用此编码，令分界降至 $L/\ell^3$，把该损失降至 $o(T)$ 并保持 $J/T\to1$。[McKenna，*Sunflowers in Lattices*](https://doi.org/10.37236/1963) · [Sunder 等，4 月修订稿](https://hrishis18.github.io/gcd-sunflower-paper/gcd_sunflower_obstruction.pdf?v=20260428) |
| OpenAI，2026 年 11 月 24 日 | 定理 1.1 排除 $b_r=\infty$。第 1 页定义同一个最优底数，第 34–35 页用 Abbott 的超乘性证明组合增长极限。此处的输入仅是集合族定理。[固定版本的预印本](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf) |
| Hughes、Kitamura，2026 年 11 月 | Hughes 的 11 月 25 日提交给出某个 $c_r$ 的整数上界 $F_r(N)\le N^{c_r/\log\log N}$，11 月 29 日有独立重跑记录。Kitamura 自 11 月 26 日起的公开形式化给出 Formal Conjectures 的三条 #535 命题。配合旧下界已得 $\log F_r(N)=\Theta_r(T)$。这三条声明中都没有最优常数的极限。[Hughes 提交与回放](https://erdosproblemaday.com/submission/3a53zq) · [Kitamura 固定提交](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/tree/e98df24dbb6033eaf4ba4e90153ed12931607a04) |

检索覆盖 Erdős 的原文和后续回顾、Abbott 早期论文与学位论文、相关文献的引用链、#535 论坛、固定版本的向日葵预印本、2026 年 11 月下旬至 12 月 3 日可检索的论文、代码与提交。12 月的有限计算报道扩展了 $F_3(N)$ 的算例范围。已读来源中未找到对**所有固定 $r\ge3$** 明确写出并证明本式的先行文本。早期原刊的全文缺口和近期材料的索引滞后使全球首创权无法确定。这里给出的证明把损失为 $o(T)$ 的上界与 Abbott 的下界放在同一最优常数上。[#535 问题与讨论](https://www.erdosproblems.com/forum/thread/535) · [12 月有限计算修订稿](https://isitsolved.com/journal/2612.00648/the-first-twenty-element-set-avoiding-equal-pairwise-gcds)

## 6. 可复核的证明与机器证据

**书面证明。** 独立审阅者逐段核对了第 1–5 节及摘要，对象为历史冻结文本前 12,963 个原始 UTF-8 字节，SHA-256 为 `fd2c8f718a2979836249d0a58de01cf26f5f34453164890d3c1d02381ac76df9`（其中第 1–3 节及摘要的复核见 [erdos535-review.md](erdos535-review.md)）。第 1–5 节在本仓库保持原样未改。

按 **Reference-Gated** 规范，形式化产物严格划分为“纯内核证明（Kernel-Only）”和“单一源锁定外部参考门（Reference-Gated）”两层，均固定构建于 Lean `v4.34.1` 与 Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`（与上游 `openai/math` 提交 `3344da59991ed94f9ba711217b29c1d760badfa6` 完全同版本，保证 `.olean` 二进制兼容）：

| Lean 源码 | 信任分类 | 与书面论证的对应及主要端点 |
| --- | --- | --- |
| [Erdos535ValuationLayers.lean](Erdos535ValuationLayers.lean) | `kernel_derived`（纯标准公理） | `finite_upper_bound` 证明第 2 节分层不等式；`card_le_uniformMax` 和 `uniformMax_attained_finite` 连接任意有限族与固定可数底集极值；`eventually_upper_bound_at_optimalBase` 给出第 2 节上极限。 |
| [Erdos535BlockProduct.lean](Erdos535BlockProduct.lean) | `kernel_derived`（纯标准公理） | `exists_gcd_free_block_product` 用素数块编码任意等大族的直积；`eventually_gcd_free_block_product` 用 Mathlib 切比雪夫下界验证装入 $[N]$；`eventually_normalized_log_card_gt` 给出第 3 节逐均匀度下界。 |
| [Erdos535Limit.lean](Erdos535Limit.lean) | `kernel_derived`（纯标准公理） | `extremalGcd_attained`、`tendsto_normalizedGcd_optimalRate`、`tendsto_normalizedThreshold_optimalRate`（无条件 `EReal` 极限，$r\ge2$）；`optimalBase_eq_exp_optimalRate`、`optimalRate_ne_top_of_fixedPetalBound`、`tendsto_normalizedGcd_log_optimalBase`、`tendsto_normalizedThreshold_log_optimalBase`（条件实数极限）。 |
| [Erdos535Constants.lean](Erdos535Constants.lean) | `kernel_derived`（纯标准公理） | 第 1、4 节组合常数性质：`uniformMax_one`（$M_r(1)=r-1$）、`sub_one_le_optimalBase`（$r-1\le b_r$）、`card_le_uniformMax_of_card_le`（私有哑元补齐）、`uniformMax_supermultiplicative`（Abbott 超乘性）、`tendsto_uniformRoots_optimalBase`（Fekete 根极限 $M_r(k)^{1/k}\to b_r$）。 |
| [Erdos535OpenAISunflowerStatement.lean](Erdos535OpenAISunflowerStatement.lean) | `author_definition` / `Prop`（零公理） | 逐字匹配上游 `OAI.Combinatorics.Sunflower.erdosRadoSunflower`（`FixedBase.lean#L41-L48`）的纯命题声明 `OpenAIFixedPetalSunflowerStatement`。 |
| [Erdos535ReferenceGate.lean](Erdos535ReferenceGate.lean) | `external_result`（单一源锁定参考门） | 仅引入一条经审计的外部公理 `openai_erdosRadoSunflower`（门禁 `RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`），与上述内核模块和元素级交集桥接合成无条件实数端点 `optimalRate_ne_top_refGated`、`erdos535_limit_refGated`、`erdos535_equation_eight_refGated`、`sub_one_le_optimalBase_refGated` 和 `tendsto_uniformRoots_optimalBase_refGated`（唯一前提为 $r\ge3$）。 |
| [Erdos535OpenAI.lean](Erdos535OpenAI.lean) | 上游直连目标（非门禁） | 直接导入 `OAI.Combinatorics.Sunflower.FixedBase` 实例化的 `erdos535_limit` 与 `erdos535_equation_eight`，供已从源码编译全部 7,314 个上游模块的 Lean `4.34.1` 环境执行非门禁端到端重放。 |

**机器审计与参考门证据。**
- 纯内核切片的 12 条具名端点（`Erdos535Limit` 7 条 + `Erdos535Constants` 5 条）公理依赖严格限定为 `propext`、`Classical.choice`、`Quot.sound`，经 `--trust=0` 编译与 `leanchecker --fresh` 重放。[纯内核策略](erdos535-kernel-policy.json)
- Reference-Gated 切片的 5 条具名端点（`Erdos535ReferenceGate`）公理依赖严格限定为上述三条标准公理加上 `Erdos535ReferenceGate.openai_erdosRadoSunflower`，并在运行期校验命题文件 SHA-256、门禁清单与 `leanchecker --fresh Erdos535ReferenceGate`。[参考门策略](erdos535-refgated-policy.json) · [门禁清单](erdos535-reference-gates.json) · [门禁证据](erdos535-reference-gate-evidence.json) · [检验脚本](erdos535-kernel-check.py)
- 外部定理的原始文献与上游形式化已在 [门禁证据](erdos535-reference-gate-evidence.json) 中通过 SHA-256 锁定至 OpenAI 2026 年 11 月 24 日预印本定理 1.1、`openai/math` 提交 `3344da59991ed94f9ba711217b29c1d760badfa6`（`FixedBase.lean#L41-L48`）以及第三方对全部 7,315 个模块的 `leanchecker --fresh` 独立全环境重放记录。[上游原定理源码](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48) · [第三方全环境重放记录](https://github.com/pw/erdosproblemaday-verification/tree/main/20/openai-sunflower-replayed)
