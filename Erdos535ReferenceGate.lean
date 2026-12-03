import Erdos535Limit
import Erdos535Constants
import Erdos535OpenAISunflowerStatement

/-!
# Reference-Gated finite-real endpoints for Erdős #535

This module introduces **one audited external Reference Gate**:
`RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1` (`openai_erdosRadoSunflower`), matching
verbatim `OAI.Combinatorics.Sunflower.erdosRadoSunflower` from `openai/math` at
`3344da59991ed94f9ba711217b29c1d760badfa6`
(`lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48`; preprint
*An exponential bound for sunflowers*, November 24, 2026, Theorem 1.1).

Using this single audited external axiom and the kernel-only modules
`Erdos535BlockProduct`, `Erdos535ValuationLayers`, `Erdos535Limit`, and
`Erdos535Constants`, it derives the unconditional finite-real Erdős #535 limit,
the original equation (8) threshold limit, the lower bound `r - 1 ≤ b_r`, and
the Fekete root limit `M_r(k)^{1/k} → b_r` for every fixed `r ≥ 3`.
-/

open Filter
open scoped Topology

namespace Erdos535ReferenceGate

/-- Reference Gate `RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`:
OpenAI, *An exponential bound for sunflowers* (Nov 24, 2026), Theorem 1.1;
formalized as `OAI.Combinatorics.Sunflower.erdosRadoSunflower` in
`openai/math` @ `3344da59991ed94f9ba711217b29c1d760badfa6`,
`lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48`,
independently replayed with `leanchecker --fresh` in
`pw/erdosproblemaday-verification` (`20/openai-sunflower-replayed`). -/
axiom openai_erdosRadoSunflower.{u} : OpenAIFixedPetalSunflowerStatement.{u}

/-- Finiteness of `optimalRate r` for every `r ≥ 3`, gated on
`RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`. -/
theorem optimalRate_ne_top_refGated {r : ℕ} (hr : 3 ≤ r) :
    Erdos535Limit.optimalRate r ≠ ⊤ := by
  classical
  obtain ⟨C, hC, hsun⟩ := openai_erdosRadoSunflower.{0} r hr
  apply Erdos535Limit.optimalRate_ne_top_of_fixedPetalBound hC
  intro k F hu hbig
  obtain ⟨G, hG, hcard, K, hK⟩ := hsun k _ F hu hbig
  refine ⟨G, hG, hcard, K, ?_⟩
  intro A hA B hB hne
  ext x
  rw [← hK A hA B hB hne]
  simp

/-- Unconditional finite-real limit for `F_r(N)` (`r ≥ 3`), gated on
`RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`. -/
theorem erdos535_limit_refGated {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (Erdos535Limit.normalizedGcd r) atTop
      (𝓝 (Real.log (Erdos535ValuationLayers.optimalBase r))) :=
  Erdos535Limit.tendsto_normalizedGcd_log_optimalBase (by omega)
    (optimalRate_ne_top_refGated hr)

/-- Unconditional finite-real limit for Erdős (1964) equation (8)
(`f_r(N) = F_r(N) + 1`, `r ≥ 3`), gated on `RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`. -/
theorem erdos535_equation_eight_refGated {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun N : ℕ =>
        Real.log ((Erdos535Limit.extremalGcd r N : ℝ) + 1) *
          Real.log (Real.log N) / Real.log N)
      atTop (𝓝 (Real.log (Erdos535ValuationLayers.optimalBase r))) :=
  Erdos535Limit.tendsto_normalizedThreshold_log_optimalBase (by omega)
    (optimalRate_ne_top_refGated hr)

/-- Unconditional lower bound `r - 1 ≤ b_r` (`r ≥ 3`), gated on
`RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`. -/
theorem sub_one_le_optimalBase_refGated {r : ℕ} (hr : 3 ≤ r) :
    ((r - 1 : ℕ) : ℝ) ≤ Erdos535ValuationLayers.optimalBase r :=
  Erdos535Constants.sub_one_le_optimalBase (by omega)
    (optimalRate_ne_top_refGated hr)

/-- Unconditional Fekete root limit `M_r(k)^{1/k} → b_r` (`r ≥ 3`), gated on
`RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1`. -/
theorem tendsto_uniformRoots_optimalBase_refGated {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun k : ℕ => ((Erdos535ValuationLayers.uniformMax r k).toNat : ℝ) ^ ((k : ℝ)⁻¹))
      atTop (𝓝 (Erdos535ValuationLayers.optimalBase r)) :=
  Erdos535Constants.tendsto_uniformRoots_optimalBase (by omega)
    (optimalRate_ne_top_refGated hr)

end Erdos535ReferenceGate

#print axioms Erdos535ReferenceGate.optimalRate_ne_top_refGated
#print axioms Erdos535ReferenceGate.erdos535_limit_refGated
#print axioms Erdos535ReferenceGate.erdos535_equation_eight_refGated
#print axioms Erdos535ReferenceGate.sub_one_le_optimalBase_refGated
#print axioms Erdos535ReferenceGate.tendsto_uniformRoots_optimalBase_refGated
