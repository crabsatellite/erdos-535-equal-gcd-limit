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

## What the proofs check

For an integer $n$, record the exponents of the primes at most $y$. The [finite bound](Erdos535ValuationLayers.lean) counts these records with exponent $\pi(y)$, the number of primes at most $y$. The lemma `primeVector_eq_smallVector` shows why deleting all the nonprime coordinates preserves the information used by the proof. The theorem `finite_upper_bound` uses this fact, and `finite_upper_bound_relaxed` then applies $\pi(y)\le y$ for the asymptotic estimate.

The [limit proof](Erdos535Limit.lean) gives both the normalized maximum and the forcing threshold in the extended nonnegative reals. The [prime block construction](Erdos535BlockProduct.lean) and the [root limit](Erdos535Constants.lean) use only the standard axioms of Lean.

The step from the extended limit to a finite real constant uses the exponential sunflower theorem. In the default build [one explicit axiom](Erdos535ReferenceGate.lean) supplies that result. Its [precise statement](Erdos535OpenAISunflowerStatement.lean) is matched to the [upstream theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48). The optional [direct import](Erdos535OpenAI.lean) requires the upstream library. The code does not give a numerical value for $b_r$.

## Building and Checking Locally

### Build with Lake

```powershell
# Requires elan and leanprover/lean4:v4.34.1 (see lean-toolchain)
lake exe cache get
lake build
```

The default target `Erdos535` in [lakefile.toml](lakefile.toml) (dependencies pinned in [lake-manifest.json](lake-manifest.json)) compiles all six modules listed in the configuration with `--trust=0`.

Use the sources at the same commit as the paper. Precompiled files in a release are specific to the source revision recorded in its manifest.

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
