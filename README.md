# Erdős #535：等两两最大公约数的极限

对每个固定整数 $r\ge3$，设 $F_r(N)$ 是 $[1,N]$ 中避开 $r$ 个两两最大公约数相同的不同整数的最大族大小，$M_r(k)$ 是 $k$ 元无 $r$ 瓣向日葵族的最大大小。本项目证明

$$
\lim_{N\to\infty}\frac{\log F_r(N)\,\log\log N}{\log N}
=\log\!\left(\sup_{k\ge1}M_r(k)^{1/k}\right).
$$

报告区分了最优常数的精确刻画和它的数值。Abbott 1966 年的式 (7) 已给出一般下界；他在 1965 年的博士论文还陈述了三瓣情形的同底数条件上界。完整文献范围和证明见[主稿](erdos535-limit.md)，历史独立审阅见[审阅记录](erdos535-review.md)。

## 已检查的定理

| 对象 | 证据 |
| --- | --- |
| 纸面定理 | [主稿 §§1–5](erdos535-limit.md) 给出全部固定 $r\ge3$ 的实数极限，也处理原强迫阈值 $F_r(N)+1$。 |
| 本地 Lean 三个模块 | [估值层上界](Erdos535ValuationLayers.lean)、[Abbott 下界](Erdos535BlockProduct.lean)和[两侧合成](Erdos535Limit.lean)在 Lean 4.30.0-rc2 检查过。无条件端点给出扩展实数极限。最优底数有限时的两个实数端点一并通过。冻结的 Atlas 来源提交为 `d7cdb5eec63c3b9889749c829397edeea399732e`。签名收据按仓库和 HEAD 确定适用范围。 |
| 上游有限性 | 固定瓣数定理有独立重放记录，使用 Lean 4.34.1。[上游证明](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean) · [重放记录](https://github.com/pw/erdosproblemaday-verification/tree/main/20/openai-sunflower-replayed) |
| 本仓库的接口修正 | [Erdos535OpenAI.lean](Erdos535OpenAI.lean) 直接调用上游原定理。上游的任意类型参数与本地固定底集所选用的可判定相等实例会产生不同的有限集交表达式。修正版保留上游返回的同一子族、基数和花心，逐元素证明对应交集相等。用上游声明的原始量词和结论类型，在 4.30.0-rc2 对修正版中完全相同的转换证明体执行检查，退出 0。两条仅以 $r\ge3$ 为条件的真实上游导入端点仍待在同一 4.34.1 环境中编译并重放。 |

## 验证入口

[Lake 配置](lakefile.toml)和[工具链版本](lean-toolchain)固定上游仓库、其 Lean 子目录与工具链。默认目标是 `Erdos535OpenAI`，要求实际加载 `OAI.Combinatorics.Sunflower.FixedBase`。上游依赖已经准备好的同版本环境可检查 `erdos535_limit` 与 `erdos535_equation_eight`。在此工作区，昂贵的构建或重放须经相应的 Paper Infrastructure 执行租约。

现有[签名策略](erdos535-kernel-policy.json)检查三个本地模块。[验证脚本](erdos535-kernel-check.py)默认读取本机 theorem-notary 中锁定的 Mathlib 缓存，亦可通过 `ERDOS535_MATHLIB` 指向相同提交及依赖清单。脚本会验证工具链摘要、依赖版本、七条端点及其公理表，并在租约下运行 `leanchecker --fresh`。Paper Infrastructure 的 `verification-receipt-verify` 操作只读验证当前仓库的收据。
