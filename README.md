# Erdős #535：等两两最大公约数的极限（Reference-Gated 形式化）

对每个固定整数 $r\ge3$，设 $F_r(N)$ 是 $[1,N]$ 中避开 $r$ 个两两最大公约数相同的不同整数的最大族大小，$M_r(k)$ 是 $k$ 元无 $r$ 瓣向日葵族的最大大小。本项目证明

$$
\lim_{N\to\infty}\frac{\log F_r(N)\,\log\log N}{\log N}
=\log\!\left(\sup_{k\ge1}M_r(k)^{1/k}\right).
$$

报告区分了最优常数的精确刻画和它的数值。Abbott 1966 年的式 (7) 已给出一般下界；他在 1965 年的博士论文还陈述了三瓣情形的同底数条件上界。完整文献范围和证明见[主稿](erdos535-limit.md)，历史独立审阅见[审阅记录](erdos535-review.md)。

## 信任边界与验证分层（Reference-Gated 标准）

本项目固定构建于 **Lean `v4.34.1`** 与 **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`**（与 `openai/math` 提交 `3344da59991ed94f9ba711217b29c1d760badfa6` 完全同版本），按 **Reference-Gated** 标准严格区分“纯内核证明”与“源锁定外部参考门”：

| 层级 | 模块 | 信任类别与公理集合 | 覆盖内容 |
| --- | --- | --- | --- |
| **纯内核核心** | [Erdos535BlockProduct.lean](Erdos535BlockProduct.lean)<br>[Erdos535ValuationLayers.lean](Erdos535ValuationLayers.lean)<br>[Erdos535Limit.lean](Erdos535Limit.lean)<br>[Erdos535Constants.lean](Erdos535Constants.lean) | `kernel_derived`<br>仅 `[propext, Classical.choice, Quot.sound]` | §2 素数幂估值分层上界、§3 Abbott 素数块下界、无条件扩展实数 (`EReal`) 极限（$r\ge2$）、条件实数极限（给出 `optimalRate r ≠ ⊤` 即成立）、$M_r(1)=r-1$、$r-1\le b_r$、私有哑元补齐、Abbott 超乘性 $M_r(k+h)\ge M_r(k)M_r(h)$ 及 Fekete 极限 $M_r(k)^{1/k}\to b_r$（共 12 条具名内核端点）。 |
| **纯命题规范** | [Erdos535OpenAISunflowerStatement.lean](Erdos535OpenAISunflowerStatement.lean) | `author_definition` / `Prop`<br>零公理 | 逐字匹配 `OAI.Combinatorics.Sunflower.erdosRadoSunflower`（`FixedBase.lean#L41-L48`）的纯命题类型定义 `OpenAIFixedPetalSunflowerStatement`。 |
| **参考门端点** | [Erdos535ReferenceGate.lean](Erdos535ReferenceGate.lean) | `external_result`<br>标准公理 + 1 条源锁定参考门 `RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1` | 引入 `openai_erdosRadoSunflower` 并经内核验证的元素级交集桥接得出仅以 $r\ge3$ 为前提的无条件实数极限 `erdos535_limit_refGated`、`erdos535_equation_eight_refGated`、`sub_one_le_optimalBase_refGated` 与 `tendsto_uniformRoots_optimalBase_refGated`。 |
| **上游直连目标** | [Erdos535OpenAI.lean](Erdos535OpenAI.lean) | 非门禁上游直连（默认未编入缓存） | 直接 `import OAI.Combinatorics.Sunflower.FixedBase`，供已从源码编译全部 7,314 个上游模块的同版本环境执行无外部公理的端到端重放。 |

### 外部参考门 `RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1` 的源锁定依据

- **引用文献**：OpenAI, *An exponential bound for sunflowers* (November 24, 2026), Theorem 1.1（预印本 PDF 526,195 字节，SHA-256 `47b3518a852dfa303732ff3158124b4f8d700ac1d4ea983140ff86c649ee990c`）。
- **上游 Lean 原声明**：`openai/math` 提交 `3344da59991ed94f9ba711217b29c1d760badfa6` 中 [`FixedBase.lean#L41-L48`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48)（2,314 字节，SHA-256 `989d293114bb6a8873f8038a4196e515ada94dfac46f06c6a79cffd48ea19a52`）。
- **独立全环境重放**：[`pw/erdosproblemaday-verification` (`20/openai-sunflower-replayed`)](https://github.com/pw/erdosproblemaday-verification/tree/main/20/openai-sunflower-replayed) 已以 Lean `v4.34.1` + Mathlib `d13f23b7` 从源码编译 7,315/7,315 个模块并完成 `leanchecker --fresh` 验证（耗时 59,837 s，公理仅含 `[propext, Classical.choice, Quot.sound]`）。
- **本仓库门禁锁**：[erdos535-reference-gates.json](erdos535-reference-gates.json) 与 [erdos535-reference-gate-evidence.json](erdos535-reference-gate-evidence.json) 绑定上述摘要与 `Erdos535OpenAISunflowerStatement.lean` 的 SHA-256（`f0cca95babe07e99d7df85a1dfcc5fe657d60fb40fbe2b2a3b3389d9674e7862`）。

## 复现构建与缓存恢复

### 从源码构建

```powershell
# 需已安装 elan 与 leanprover/lean4:v4.34.1（见 lean-toolchain）
lake exe cache get
lake build
```

默认目标 `Erdos535`（定义于 [lakefile.toml](lakefile.toml)，依赖锁定于 [lake-manifest.json](lake-manifest.json)）以 `--trust=0` 构建上述全部 6 个模块。

### 从 Release `v1.0.0` 恢复预编译 `.olean` 缓存

GitHub Release `v1.0.0` 附带 `erdos535-lean-cache-v1.0.0.zip` 与 `release-manifest-v1.0.0.json`，包含本项目 6 个模块的 `.olean` / `.olean.server` / `.olean.private` / `.ilean`、依赖清单、参考门锁文件以及两份签名收据。恢复方式：

```powershell
lake exe cache get
Expand-Archive -Path erdos535-lean-cache-v1.0.0.zip -DestinationPath . -Force
lake build
```

### 签名验证策略与检查器

- **纯内核验证**：[erdos535-kernel-policy.json](erdos535-kernel-policy.json)（`trust_mode: "kernel-only"`，`trust_zero: true`）通过 [erdos535-kernel-check.py](erdos535-kernel-check.py) `--mode kernel-only` 从零目录以 `--trust=0` 编译 5 个纯内核模块、核对 12 条端点的公理清单并执行 `leanchecker --fresh`。
- **Reference-Gated 验证**：[erdos535-refgated-policy.json](erdos535-refgated-policy.json) 通过 `--mode reference-gated` 额外校验门禁 SHA-256、编译并核对 `Erdos535ReferenceGate` 的 5 条端点公理清单，并执行 `leanchecker --fresh Erdos535ReferenceGate`。
