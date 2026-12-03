import Mathlib.Data.Finset.Card

/-!
# Source-locked statement of OpenAI's fixed-petal sunflower theorem

This module contains only the pure proposition `OpenAIFixedPetalSunflowerStatement`
and introduces **zero axioms**. It matches the exact statement of
`OAI.Combinatorics.Sunflower.erdosRadoSunflower` in `openai/math` at commit
`3344da59991ed94f9ba711217b29c1d760badfa6`,
`lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48` (Theorem 1.1 of
OpenAI, *An exponential bound for sunflowers*, November 24, 2026).
-/

open scoped Classical

namespace Erdos535ReferenceGate

universe u

/-- Exact statement of `OAI.Combinatorics.Sunflower.erdosRadoSunflower`
(`openai/math` @ `3344da59991ed94f9ba711217b29c1d760badfa6`,
`lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48`):
for every `r ≥ 3`, there exists `C ≥ 1` such that every `k`-uniform family
of more than `C ^ k` distinct finite sets contains an `r`-sunflower. -/
def OpenAIFixedPetalSunflowerStatement : Prop :=
  ∀ (r : ℕ), 3 ≤ r →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

end Erdos535ReferenceGate
