# Erdős #535 首项常数的独立审查

审查日期为 2026 年 12 月 3 日。**结论是纸面全证，Lean 内核另核。** 核对了题目、摘要、定义、定理及上下界的完整推导。证明使用经典 Erdős–Rado 界、切比雪夫的素数计数下界及 OpenAI 固定瓣数向日葵定理，其中最后一项提供组合底数的有限性。本次审查未运行 Lean。

## 审查范围与复算

审查对象为 [erdos535-limit.md](erdos535-limit.md) 从文件起首到第 4 节标题前的全部字节，保留第 3 节结束后的空行。把 CRLF 和单独 CR 归一为 LF，其余字节不变。正文共 7,279 字节，含 87 个 LF。

SHA-256 为 `18a0d6baa84ce1492066066a3bb61e180bb7c6a774b954d70917903a7625c4ca`。

从仓库根目录运行以下 PowerShell 命令即可复算。

```powershell
@'
from hashlib import sha256
from pathlib import Path

raw = Path("erdos535-limit.md").read_bytes()
normalized = raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
marker = "## 4. \u5e38\u6570\u7684\u542b\u4e49\n".encode("utf-8")
assert normalized.count(b"\n" + marker) == 1
body, _, _ = normalized.partition(marker)
assert body.startswith(b"# ") and body.endswith(b"\n\n")
print(sha256(body).hexdigest(), len(body), body.count(b"\n"))
'@ | python -
```

## 逐行检查

| 主稿行号 | 核对结果 |
| --- | --- |
| 1–13 | 1964 年原文第 644 页定义 $f_r(N)$ 为强迫出现 $r$ 个两两最大公约数相同的互异整数所需的最小族大小。第 646 页式 (8) 对该阈值问极限并问其值。最大可避免族大小与强迫阈值恰差一，若 $F_r(N)=N$ 则按通常约定 $N+1$ 真空地强迫。第 86 行证明对数之差至多 $\log 2$，除以 $T\to\infty$ 后趋于零。[Erdős 原文，第 644–646 页](https://users.renyi.hu/~p_erdos/1964-10.pdf) |
| 15–23 | 可实现的族大小是包含 1 的有界正整数集合，一个取到最大值的族只用到有限并集。私有哑元补齐保持成员互异和两两交集，故大小至多 $k$ 的强迫阈值为 $M_r(k)+1$。$M_r(0)=1$，而 $M_r(1)=r-1$。OpenAI 定理 1.1 对每个固定 $r\ge3$ 和全部 $k\ge1$ 给出统一指数底数，故 $r-1\le b_r<\infty$。上确界即使从未达到，仍逐个主宰 $M_r(j)^{1/j}$。[经典界](https://doi.org/10.1112/jlms/s1-35.1.85) · [OpenAI 定理 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf#page=1) |
| 27–38 | 充分大的 $N$ 保证 $\ell>0$ 和 $y>1$。每个小素数坐标最多有 $1+\lfloor L/\log 2\rfloor$ 个取值。用 $\pi(y)\le y$ 即得 $\log Q=O(L/\ell^2)=o(T)$。第 33 行取到 $F_r(N)$ 的非空族，保证 $Q\ge1$，也保证第 51 行的 $Q$ 在计数这个极值族。若 $y$ 恰是素数，该素数归入小素数坐标。 |
| 40–46 | 一个固定小素数层内 $s$ 固定，$n\mapsto h\mapsto D(h)$ 单射。不同小素数层可用到相同的 $D(h)$，求和按层计数，避免把它们合并。每个素数的标签是整数初段，两初段的交是较短者，正对应估值的最小值。粗糙部没有共同素数时，交集为空，原整数最大公约数是 $s$。若 $s=1$，共同最大公约数为 1，仍计入禁形。$h=1$ 也符合这些等式。 |
| 48–58 | $D(h)$ 的大小计入每个素数的全部重数，故 $\lvert D(h)\rvert\log y\le\log h\le L$ 对 $h=1$ 也成立。大小零层至多对应一个 $h=1$，它的上界是 $M_r(0)=b_r^0=1$。固定正大小 $j$ 后可直接应用 $M_r(j)$。由 $b_r\ge2$ 知所有 $M_r(j)\le b_r^J$。又有 $J/T=\ell/(\ell-3\log\ell)+O(1/T)\to1$ 且 $\log(J+1)=O(\ell)=o(T)$，所以求和的两个损耗均不改变首项。 |
| 63–71 | 块间使用不同素数，唯一分解从整数恢复每一块的选择，因此有 $M^t$ 个不同整数。潜在反例是互异整数的投影发生重复。若 $B_u=B_v$，公共交集 $K_i$ 等于整个 $B_u$，其他投影都包含 $B_u$，因等势而相等。若投影全部互异，它们就是 $\mathcal A$ 中禁止的向日葵。若 $K_i=\varnothing$，重复分支会迫使 $k=0$，在下界构造中无法出现。全局公共最大公约数为 1 时，这一论证同样成立。每块只能全部等同，和整数互异矛盾。[Abbott，定理 1 与式 (7)](https://doi.org/10.4153/CMB-1966-019-1) |
| 73–80 | 固定 $m,k,\varepsilon$ 后，$mt=O(T)$。由 $\pi(x)\gg x/\log x$ 可反解 $p_{mt}=O(T\log(2T))=O(L)$。构造的每个数恰有 $kt$ 个不同素因子。取上界 $\log p_{mt}\le\ell+C$，固定 $\varepsilon>0$ 保证对所有充分大的 $N$ 有 $(1-\varepsilon)(1+C/\ell)\le1$。这说明每个数都在 $[N]$，并覆盖取整。 |
| 80–86 | 固定 $k,\varepsilon$ 时 $t/T\to(1-\varepsilon)/k$。先取 $N\to\infty$，再令 $\varepsilon\downarrow0$，最后对各固定 $k$ 取上确界。这不要求 $k$ 随 $N$ 变化，也不要求余项对 $k$ 一致。上下极限吻合，指数形式等价，强迫阈值满足同一式 (8)。 |

重复投影的判别确实依赖等势。例如 $\{a\},\{a\},\{a,b\}$ 具有相同的两两交集，但三集合并非全部相同。主稿在每块从同一个 $k$ 元族取成员，排除了此例。另做了小规模独立检查。以五边形的五条边作 $k=2,r=3$ 的初始族，两个素数块生成 25 个互异整数，其 2,300 个三元组均未出现两两最大公约数全相同。

## 文献先例与结论边界

- Erdős 1964 年给出组合指数上界到算术指数上界的条件联系，并在式 (8) 提出极限问题。1973 年他记录 Abbott 的疑问及一个额外要求 $\gcd(a_i/d,d)=1$ 的加强版。当前端点是 1964 年的普通等最大公约数问题，素数幂层编码只需要该原始条件。[Erdős 1964 年原文](https://users.renyi.hu/~p_erdos/1964-10.pdf#page=3) · [Erdős 1973 年第 123 页](https://www.renyi.hu/~p_erdos/1973-21.pdf#page=7)
- Abbott 1965 年博士论文 §4.1 将 $\varphi(\ell,r)$ 定义为这里的 $M_r(\ell)$，§4.3 将 $f(n)$ 定义为这里的 $F_3(n)$。第 55 页原扫描写出 $\varphi(\ell,3)<c^\ell$ 蕴含 $f(n)<c^{\log n/\log\log n}$，两处是同一个 $c$，当页没有该推导的证明。对任意 $c>b_3$ 应用该表述并令 $c\downarrow b_3$，即包含三瓣情形的条件尖锐上极限。该页另给一般瓣数下界。三瓣同底数上界的条件表述应归功于 Abbott。[博士论文 §4.1 定义](https://archive.org/download/Abbott1965/Abbott1965.pdf#page=109) · [§4.3 定义](https://archive.org/download/Abbott1965/Abbott1965.pdf#page=125) · [第 55 页](https://archive.org/download/Abbott1965/Abbott1965.pdf#page=129)
- Abbott 1966 年式 (7) 已为每个固定块大小和瓣数给出下界。对这些固定块大小的下极限界取上确界即得 $\log b_r$。该文定理 1 的乘法性给出组合侧的根极限。OpenAI 2026 年论文定义最优底数 $b_r$，证明它有限，并在第 34 页将组合根极限归于 Abbott 的乘积。该预印本没有写出算术首项等式。[Abbott 1966 年论文](https://doi.org/10.4153/CMB-1966-019-1) · [OpenAI 论文第 34 页](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf#page=34)
- Sunder、Kumrawat、Cheri 4 月原稿已给出 $(p,j)$ 编码、光滑部纤维和私有哑元补齐。他们取 $y=L$，计数因子的对数控制到 $O(T)$。论坛上答复 Tao 时亦明确只匹配指数尺度。11 月 Hughes 和 Kitamura 的公开 Lean 实现使用约 $\sqrt L$ 的截断，公开端点给出可用指数上界。它们未写出与最优组合底数相等的首项。在已核资料中仍未找到一般 $r$ 的精确算术等式，优先权待定。[4 月原稿](https://hrishis18.github.io/gcd-sunflower-paper/gcd_sunflower_obstruction.pdf?v=20260428) · [论坛讨论](https://www.erdosproblems.com/forum/thread/535) · [Hughes 公开源码](https://github.com/LynnAnalytics/math/blob/1d3535fbab74f4366d876be1ef9bb9f937207558/erdos535.lean) · [Kitamura 项目](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/e98df24dbb6033eaf4ba4e90153ed12931607a04/README.md)

本次通过的纸面证明给出任意固定 $r\ge3$ 的极限存在和组合刻画。$b_r$ 的精确数值或随 $r$ 的显式公式仍待确定。
