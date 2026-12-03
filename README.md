# The Limiting Growth of Sets Avoiding Equal Pairwise Greatest Common Divisors

Preprint and Lean 4 formalization by Alex Chengyu Li, resolving the limit question in equation (8) of [Erdős (1964)](https://users.renyi.hu/~p_erdos/1964-10.pdf#page=3) (the sharp asymptotic-constant question from the paper originating [Erdős Problem #535](https://www.erdosproblems.com/535)).

For a fixed integer $r \ge 3$, let $F_r(N)$ be the maximum cardinality of a subset $A \subseteq \{1,\ldots,N\}$ containing no $r$ distinct integers whose pairwise greatest common divisors are all equal, and let $f_r(N) = F_r(N) + 1$ be Erdős's forcing threshold. Let $M_r(k)$ be the maximum cardinality of a family of distinct $k$-element subsets of $\mathbb{N}$ containing no $r$-sunflower (no $r$ distinct sets with a common pairwise intersection), and set $b_r = \sup_{k \ge 1} M_r(k)^{1/k}$. We prove that

$$
\lim_{N\to\infty}\frac{\log F_r(N)\,\log\log N}{\log N}
=\lim_{N\to\infty}\frac{\log f_r(N)\,\log\log N}{\log N}
=\log b_r,
$$

with $r - 1 \le b_r < \infty$. Abbott (1966) proved the matching lower limit via disjoint blocks of primes (and stated the $r=3$ sharp conditional upper limit in his 1965 thesis). The upper bound partitions the subset by small-prime exponents below $y = \lfloor(\log N)/(\log\log N)^3\rfloor$ and encodes large prime powers as initial segments $(p,1),\ldots,(p,v_p(n))$, keeping the fiber count subexponential while matching greatest common divisors exactly. OpenAI's exponential bound for fixed-petal sunflowers (November 2026) supplies $b_r < \infty$. Determining the numerical value of $b_r$ remains open.

[Read the paper (PDF)](Equal-Pairwise-GCD-Limit-and-Sunflower-Bases.pdf) · [LaTeX source](paper.tex)

## Paper and Theorem Summary

- **Main theorem (`Theorem 1.1`):** For every integer $r \ge 3$, $r - 1 \le b_r < \infty$ and both normalized logarithmic ratios converge to $\log b_r$.
- **Unconditional reduction (`Theorem 1.2`):** For every integer $r \ge 2$, the normalized ratios converge in $[0,\infty]$ to $\sup_{k \ge 1} (\log M_r(k))/k$ without assuming any upper bound on $b_r$.
- **Self-contained exposition:** The manuscript proves all combinatorial and elementary prime-counting prerequisites directly in place, including the Erdős–Rado bound $M_r(k) \le k!(r-1)^k$, private-element padding, the equal-cardinality intersection dichotomy, Abbott's supermultiplicativity $M_r(k+h) \ge M_r(k)M_r(h)$, Fekete's root limit $\lim_{k\to\infty} M_r(k)^{1/k} = b_r$, and an elementary proof of $p_s \le 8s\log_2(4s)$ for the $s$-th prime.

## Lean 4 Formalization and Verification Scope

The Lean 4 formalization is pinned to **Lean `v4.34.1`** and **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`** (matching `openai/math` commit `3344da59991ed94f9ba711217b29c1d760badfa6`). It separates kernel-checked local proofs from one explicitly isolated reference gate:

| Layer | Module | Axioms | Formalized content |
| --- | --- | --- | --- |
| **Kernel-only core** | [Erdos535ValuationLayers.lean](Erdos535ValuationLayers.lean)<br>[Erdos535BlockProduct.lean](Erdos535BlockProduct.lean)<br>[Erdos535Limit.lean](Erdos535Limit.lean)<br>[Erdos535Constants.lean](Erdos535Constants.lean) | `[propext, Classical.choice, Quot.sound]` | Valuation-layer upper bound, Abbott prime-block lower bound, unconditional extended-real limit ($r \ge 2$), conditional real limit given finite optimal rate, $M_r(1)=r-1$, $r-1 \le b_r$, private-element padding, supermultiplicativity $M_r(k+h) \ge M_r(k)M_r(h)$, and Fekete root limit $M_r(k)^{1/k} \to b_r$. |
| **Pure specification** | [Erdos535OpenAISunflowerStatement.lean](Erdos535OpenAISunflowerStatement.lean) | Zero axioms (`Prop` definition) | Source-locked statement `OpenAIFixedPetalSunflowerStatement` matching `OAI.Combinatorics.Sunflower.erdosRadoSunflower` (`FixedBase.lean#L41-L48`). |
| **Reference-gated endpoints** | [Erdos535ReferenceGate.lean](Erdos535ReferenceGate.lean) | Standard axioms + 1 isolated gate (`openai_erdosRadoSunflower`) | Derives `erdos535_limit_refGated`, `erdos535_equation_eight_refGated`, `sub_one_le_optimalBase_refGated`, and `tendsto_uniformRoots_optimalBase_refGated` for all $r \ge 3$ from the audited external gate `RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`. |
| **Direct upstream bridge** | [Erdos535OpenAI.lean](Erdos535OpenAI.lean) | Direct `OAI` import (not built by default) | Imports `OAI.Combinatorics.Sunflower.FixedBase` directly for environments that compile the full upstream `openai/math` tree (`erdos535_limit`, `erdos535_equation_eight`). |

### Source lock for the external reference gate

- **Upstream theorem:** OpenAI, *An exponential bound for sunflowers* (24 November 2026), Theorem 1.1; Lean source [`FixedBase.lean#L41-L48`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48) at `openai/math` commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
- **Independent full replay:** [`pw/erdosproblemaday-verification` (`20/openai-sunflower-replayed`)](https://github.com/pw/erdosproblemaday-verification/tree/main/20/openai-sunflower-replayed) built and checked all 7,315 modules with `leanchecker --fresh` under Lean `v4.34.1` and Mathlib `d13f23b7` using standard axioms only.
- **Gate manifest:** [erdos535-reference-gates.json](erdos535-reference-gates.json) and [erdos535-reference-gate-evidence.json](erdos535-reference-gate-evidence.json).

## Building and Checking Locally

### Build with Lake

```powershell
# Requires elan and leanprover/lean4:v4.34.1 (see lean-toolchain)
lake exe cache get
lake build
```

The default target `Erdos535` in [lakefile.toml](lakefile.toml) (dependencies pinned in [lake-manifest.json](lake-manifest.json)) compiles all six core and reference-gated modules with `--trust=0`.

### Restoring precompiled `.olean` cache from Release `v1.0.0`

[GitHub Release v1.0.0](https://github.com/crabsatellite/erdos-535-equal-gcd-limit/releases/tag/v1.0.0) attaches `erdos535-lean-cache-v1.0.0.zip` and `release-manifest-v1.0.0.json`, containing precompiled `.olean`, `.olean.server`, `.olean.private`, and `.ilean` files for all six modules along with the pinned manifests and verification metadata:

```powershell
lake exe cache get
Expand-Archive -Path erdos535-lean-cache-v1.0.0.zip -DestinationPath . -Force
lake build
```

### Fresh kernel check

To verify axiom inventories and replay the compiled modules with Lean's fresh type checker after `lake build`:

```powershell
lake env leanchecker --fresh Erdos535Limit
lake env leanchecker --fresh Erdos535Constants
lake env leanchecker --fresh Erdos535ReferenceGate
```

The repository also includes [erdos535-kernel-check.py](erdos535-kernel-check.py), [erdos535-kernel-policy.json](erdos535-kernel-policy.json), and [erdos535-refgated-policy.json](erdos535-refgated-policy.json), which record the exact 12 kernel-only endpoints and 5 reference-gated endpoints audited under `--trust=0`.

## License and Citation

- **Lean formalization and verification scripts:** [MIT License](LICENSE).
- **Manuscript (`paper.tex`, `Equal-Pairwise-GCD-Limit-and-Sunflower-Bases.pdf`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Citation metadata:** See [CITATION.cff](CITATION.cff).

Alex Chengyu Li. *The Limiting Growth of Sets Avoiding Equal Pairwise Greatest Common Divisors*. December 2026.
