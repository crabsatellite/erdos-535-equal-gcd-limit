import Erdos535Limit
import OAI.Combinatorics.Sunflower.FixedBase

/-! The direct non-gated finite-real formulation of Erdős (1964), equation (8).
The upstream dependency is openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6.
This module requires a common Lean 4.34.1 / Mathlib d13f23b7 environment where
`OAI.Combinatorics.Sunflower.FixedBase` is compiled; `Erdos535ReferenceGate.lean`
provides the source-locked Reference-Gated endpoint using the exact same statement
and intersection bridge. -/

open Filter
open scoped Topology

namespace Erdos535Limit

theorem optimalRate_ne_top {r : ℕ} (hr : 3 ≤ r) : optimalRate r ≠ ⊤ := by
  classical
  obtain ⟨C, hC, hsun⟩ := OAI.Combinatorics.Sunflower.erdosRadoSunflower r hr
  apply optimalRate_ne_top_of_fixedPetalBound hC
  intro k F hu hbig
  obtain ⟨G, hG, hcard, K, hK⟩ := hsun k _ F hu hbig
  refine ⟨G, hG, hcard, K, ?_⟩
  intro A hA B hB hne
  ext x
  rw [← hK A hA B hB hne]
  simp

theorem erdos535_limit {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (normalizedGcd r) atTop (𝓝 (Real.log (Erdos535ValuationLayers.optimalBase r))) :=
  tendsto_normalizedGcd_log_optimalBase (by omega) (optimalRate_ne_top hr)

theorem erdos535_equation_eight {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun N : ℕ => Real.log ((extremalGcd r N : ℝ) + 1) * Real.log (Real.log N) / Real.log N)
      atTop (𝓝 (Real.log (Erdos535ValuationLayers.optimalBase r))) :=
  tendsto_normalizedThreshold_log_optimalBase (by omega) (optimalRate_ne_top hr)

#print axioms erdos535_limit
#print axioms erdos535_equation_eight

end Erdos535Limit
