import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log

/-! The finite valuation-layer upper estimate for Erdős (1964), equation (8). -/

namespace Erdos535ValuationLayers

open Finset

/-- The rough part of a positive integer, encoded by its prime-exponent initial segments. -/
def roughLayers (y n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (n.primeFactors.filter (y < ·)).sigma (fun p => Icc 1 (n.factorization p))

@[simp] theorem mem_roughLayers {y n p j : ℕ} :
    ⟨p, j⟩ ∈ roughLayers y n ↔ y < p ∧ 0 < j ∧ j ≤ n.factorization p := by
  unfold roughLayers
  rw [mem_sigma, mem_filter, mem_Icc, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨⟨_, hyp⟩, hj, hjp⟩
    exact ⟨hyp, hj, hjp⟩
  · rintro ⟨hyp, hj, hjp⟩
    exact ⟨⟨Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr
      (Nat.ne_of_gt (hj.trans_le hjp)), hyp⟩, hj, hjp⟩

theorem roughLayers_gcd (y : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    roughLayers y (a.gcd b) = roughLayers y a ∩ roughLayers y b := by
  ext ⟨p, j⟩
  simp [Nat.factorization_gcd ha hb, Finsupp.inf_apply]
  tauto

theorem factorization_eq_of_roughLayers_eq {y a b p : ℕ}
    (h : roughLayers y a = roughLayers y b) (hp : y < p) :
    a.factorization p = b.factorization p := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hb : ⟨p, b.factorization p⟩ ∈ roughLayers y b :=
      mem_roughLayers.mpr ⟨hp, Nat.zero_le _ |>.trans_lt hab, le_rfl⟩
    exact hab.not_ge (mem_roughLayers.mp (h ▸ hb)).2.2
  · have ha : ⟨p, a.factorization p⟩ ∈ roughLayers y a :=
      mem_roughLayers.mpr ⟨hp, Nat.zero_le _ |>.trans_lt hba, le_rfl⟩
    exact hba.not_ge (mem_roughLayers.mp (h ▸ ha)).2.2

/-- The number of layers is the number of large prime factors, with multiplicity. -/
theorem card_roughLayers (y n : ℕ) : (roughLayers y n).card =
    ∑ p ∈ n.primeFactors.filter (y < ·), n.factorization p := by
  simp [roughLayers, card_sigma, Nat.card_Icc]

theorem pow_card_roughLayers_le (y : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (y + 1) ^ (roughLayers y n).card ≤ n := by
  rw [card_roughLayers, ← prod_pow_eq_pow_sum, prod_filter]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply prod_le_prod
      intro p hp
      split_ifs with hy
      · exact Nat.pow_le_pow_left (Nat.succ_le_of_lt hy) _
      · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = n := by
      simpa [Finsupp.prod, Nat.support_factorization]
        using Nat.prod_factorization_pow_eq_self hn

/-- Every small valuation is at most `B` when the integer is positive and below `2 ^ (B + 1)`. -/
theorem factorization_le_of_lt_two_pow {n B p : ℕ} (hn : n ≠ 0) (hB : n < 2 ^ (B + 1)) :
    n.factorization p ≤ B := by
  by_cases hp : p.Prime
  · by_contra! hb
    have h₁ : 2 ^ (B + 1) ≤ p ^ (B + 1) := Nat.pow_le_pow_left hp.two_le _
    have h₂ : p ^ (B + 1) ∣ n :=
      (hp.pow_dvd_iff_le_factorization hn).mpr hb
    exact hB.not_ge (h₁.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h₂))
  · simp [hp]

/-- A bounded vector holding the valuations at integers `1, …, y`. Nonprimes store zero. -/
def smallVector (y B n : ℕ) (p : Fin y) : Fin (B + 1) :=
  ⟨min (n.factorization (p.val + 1)) B, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem factorization_eq_of_smallVector_eq {y B a b p : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (haB : a < 2 ^ (B + 1)) (hbB : b < 2 ^ (B + 1))
    (h : smallVector y B a = smallVector y B b) (hp : p ≤ y) :
    a.factorization p = b.factorization p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hp' : p - 1 + 1 = p := by omega
  have hi := congrArg (fun f : Fin y → Fin (B + 1) => (f ⟨p - 1, by omega⟩).val) h
  simpa [smallVector, hp', min_eq_left (factorization_le_of_lt_two_pow ha haB),
    min_eq_left (factorization_le_of_lt_two_pow hb hbB)] using hi

/-- The integer family avoids `r` distinct elements with one common pairwise gcd. -/
def NoEqualPairwiseGcd (r : ℕ) (A : Finset ℕ) : Prop :=
  ¬ ∃ G ⊆ A, G.card = r ∧ ∃ d : ℕ,
    ∀ a ∈ G, ∀ b ∈ G, a ≠ b → a.gcd b = d

/-- The same distinct-set predicate as in the fixed-petal sunflower theorem. -/
def HasSunflower {α : Type*} [DecidableEq α] (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
    ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

private theorem roughLayers_injOn {y B : ℕ} {A : Finset ℕ}
    (hA : ∀ n ∈ A, n ≠ 0 ∧ n < 2 ^ (B + 1))
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, smallVector y B a = smallVector y B b) :
    Set.InjOn (roughLayers y) A := by
  intro a ha b hb hab
  obtain ⟨ha0, haB⟩ := hA a ha
  obtain ⟨hb0, hbB⟩ := hA b hb
  apply Nat.eq_of_factorization_eq ha0 hb0
  intro p
  by_cases hp : p ≤ y
  · exact factorization_eq_of_smallVector_eq ha0 hb0 haB hbB (hsmall a ha b hb) hp
  · exact factorization_eq_of_roughLayers_eq hab (lt_of_not_ge hp)

private theorem gcd_eq_of_roughInter_eq {y B : ℕ} {A : Finset ℕ}
    (hA : ∀ n ∈ A, n ≠ 0 ∧ n < 2 ^ (B + 1))
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, smallVector y B a = smallVector y B b)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (h : roughLayers y a ∩ roughLayers y b = roughLayers y c ∩ roughLayers y d) :
    a.gcd b = c.gcd d := by
  obtain ⟨ha0, haB⟩ := hA a ha
  obtain ⟨hb0, hbB⟩ := hA b hb
  obtain ⟨hc0, hcB⟩ := hA c hc
  obtain ⟨hd0, hdB⟩ := hA d hd
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha0) (Nat.gcd_ne_zero_left hc0)
  intro p
  by_cases hp : p ≤ y
  · rw [Nat.factorization_gcd ha0 hb0, Nat.factorization_gcd hc0 hd0, Finsupp.inf_apply,
      Finsupp.inf_apply, factorization_eq_of_smallVector_eq ha0 hc0 haB hcB
        (hsmall a ha c hc) hp, factorization_eq_of_smallVector_eq hb0 hd0 hbB hdB
        (hsmall b hb d hd) hp]
  · rw [← roughLayers_gcd y ha0 hb0, ← roughLayers_gcd y hc0 hd0] at h
    exact factorization_eq_of_roughLayers_eq h (lt_of_not_ge hp)

theorem no_sunflower_in_fiber {y B r : ℕ} {A : Finset ℕ}
    (hA : ∀ n ∈ A, n ≠ 0 ∧ n < 2 ^ (B + 1))
    (hsmall : ∀ a ∈ A, ∀ b ∈ A, smallVector y B a = smallVector y B b)
    (hfree : NoEqualPairwiseGcd r A) :
    ¬HasSunflower r (A.image (roughLayers y)) := by
  classical
  rintro ⟨G, hG, hr, K, hK⟩
  let T := A.filter fun n => roughLayers y n ∈ G
  have hTA : T ⊆ A := filter_subset _ _
  have hTimage : T.image (roughLayers y) = G := by
    ext S
    constructor
    · rintro hS
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hS
      exact (mem_filter.mp hn).2
    · intro hS
      obtain ⟨n, hn, rfl⟩ := mem_image.mp (hG hS)
      exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn, hS⟩, rfl⟩
  have hinj := roughLayers_injOn hA hsmall
  have hcard : T.card = r := by
    rw [← card_image_of_injOn (fun _ ha _ hb h => hinj (hTA ha) (hTA hb) h), hTimage, hr]
  apply hfree
  refine ⟨T, hTA, hcard, ?_⟩
  by_cases hPair : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hPair
    refine ⟨a.gcd b, fun c hc d hd hcd => ?_⟩
    apply gcd_eq_of_roughInter_eq hA hsmall (hTA hc) (hTA hd) (hTA ha) (hTA hb)
    have hinter {v w : ℕ} (hv : v ∈ T) (hw : w ∈ T) (hne : v ≠ w) :
        roughLayers y v ∩ roughLayers y w = K :=
      hK _ (mem_filter.mp hv).2 _ (mem_filter.mp hw).2
        (fun h => hne (hinj (hTA hv) (hTA hw) h))
    exact (hinter hc hd hcd).trans (hinter ha hb hab).symm
  · exact ⟨1, fun a ha b hb hab => (hPair ⟨a, ha, b, hb, hab⟩).elim⟩

open scoped ENat

/-- The uniform sunflower extremal cardinality on the carrier of prime-exponent pairs.
Every finite ground set embeds into this carrier. -/
noncomputable def uniformMax (r j : ℕ) : ℕ∞ :=
  sSup {m | ∃ F : Finset (Finset (Σ _ : ℕ, ℕ)),
    (∀ S ∈ F, S.card = j) ∧ ¬HasSunflower r F ∧ m = (F.card : ℕ∞)}

private theorem relabel_uniform_family {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r j : ℕ} {F : Finset (Finset α)}
    (hsize : ∀ S ∈ F, S.card = j) (hfree : ¬HasSunflower r F)
    (encode : α → β) (hinj : Set.InjOn encode (F.biUnion id : Set α)) :
    ∃ H : Finset (Finset β), (∀ S ∈ H, S.card = j) ∧ ¬HasSunflower r H ∧ H.card = F.card := by
  classical
  let U := F.biUnion id
  have hU {S : Finset α} (hS : S ∈ F) : S ⊆ U := fun a ha => mem_biUnion.mpr ⟨S, hS, ha⟩
  have hReflect {S T : Finset α} (hS : S ⊆ U) (hT : T ⊆ U)
      (he : S.image encode = T.image encode) : S = T := by
    have hsub {V W : Finset α} (hV : V ⊆ U) (hW : W ⊆ U)
        (hVW : V.image encode = W.image encode) : V ⊆ W := by
      intro a ha
      have hm := mem_image_of_mem encode ha
      rw [hVW] at hm
      obtain ⟨b, hb, hab⟩ := mem_image.mp hm
      exact (hinj (hW hb) (hV ha) hab) ▸ hb
    exact Subset.antisymm (hsub hS hT he) (hsub hT hS he.symm)
  have hFamilyInj : Set.InjOn (fun S : Finset α => S.image encode) (F : Set (Finset α)) :=
    fun _ hS _ hT => hReflect (hU hS) (hU hT)
  let H := F.image fun S => S.image encode
  have hcard : H.card = F.card := card_image_of_injOn hFamilyInj
  have hHsize : ∀ S ∈ H, S.card = j := by
    rintro _ hS
    obtain ⟨S, hSF, rfl⟩ := mem_image.mp hS
    rw [card_image_of_injOn (fun _ ha _ hb => hinj (hU hSF ha) (hU hSF hb)), hsize S hSF]
  refine ⟨H, hHsize, ?_, hcard⟩
  rintro ⟨G, hGH, hr, K, hK⟩
  let T := F.filter fun S => S.image encode ∈ G
  have hTF : T ⊆ F := filter_subset _ _
  have hTimage : T.image (fun S => S.image encode) = G := by
    ext X
    constructor
    · intro hX
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
      exact (mem_filter.mp hS).2
    · intro hX
      obtain ⟨S, hS, rfl⟩ := mem_image.mp (hGH hX)
      exact mem_image.mpr ⟨S, mem_filter.mpr ⟨hS, hX⟩, rfl⟩
  have hTcard : T.card = r := by
    rw [← card_image_of_injOn (fun _ hS _ hR => hFamilyInj (hTF hS) (hTF hR)), hTimage, hr]
  have hinter {S R : Finset α} (hS : S ∈ T) (hR : R ∈ T) (hne : S ≠ R) :
      (S ∩ R).image encode = K := by
    have hSR : (S : Set α) ∪ (R : Set α) ⊆ (U : Set α) :=
      Set.union_subset (coe_subset.mpr (hU (hTF hS))) (coe_subset.mpr (hU (hTF hR)))
    rw [image_inter_of_injOn S R (hinj.mono hSR)]
    exact hK _ (mem_filter.mp hS).2 _ (mem_filter.mp hR).2
      (fun h => hne (hFamilyInj (hTF hS) (hTF hR) h))
  apply hfree
  refine ⟨T, hTF, hTcard, ?_⟩
  by_cases hPair : ∃ S ∈ T, ∃ R ∈ T, S ≠ R
  · obtain ⟨S, hS, R, hR, hne⟩ := hPair
    refine ⟨S ∩ R, fun V hV W hW hVW => ?_⟩
    exact hReflect (inter_subset_left.trans (hU (hTF hV)))
      (inter_subset_left.trans (hU (hTF hS))) ((hinter hV hW hVW).trans (hinter hS hR hne).symm)
  · exact ⟨∅, fun S hS R hR hne => (hPair ⟨S, hS, R, hR, hne⟩).elim⟩

/-- The choice of countable ambient carrier imposes no restriction on the supremum. -/
theorem card_le_uniformMax {α : Type*} [DecidableEq α] {r j : ℕ} {F : Finset (Finset α)}
    (hsize : ∀ S ∈ F, S.card = j) (hfree : ¬HasSunflower r F) :
    (F.card : ℕ∞) ≤ uniformMax r j := by
  classical
  let U := F.biUnion id
  let encode (a : α) : Σ _ : ℕ, ℕ :=
    if h : a ∈ U then ⟨(Fintype.equivFin U ⟨a, h⟩).val, 0⟩ else ⟨0, 0⟩
  have hinj : Set.InjOn encode (U : Set α) := by
    intro a ha b hb h
    change a ∈ U at ha
    change b ∈ U at hb
    unfold encode at h
    rw [dite_eq_left ha, dite_eq_left hb] at h
    have hfin := Fin.ext (congrArg Sigma.fst h)
    exact congrArg Subtype.val ((Fintype.equivFin U).injective hfin)
  obtain ⟨H, hHsize, hHfree, hcard⟩ := relabel_uniform_family hsize hfree encode hinj
  exact le_sSup ⟨H, hHsize, hHfree, by rw [hcard]⟩

theorem uniformMax_attained {r j : ℕ} (hr : r ≠ 0) (hfinite : uniformMax r j < ⊤) :
    ∃ F : Finset (Finset (Σ _ : ℕ, ℕ)),
      (∀ S ∈ F, S.card = j) ∧ ¬HasSunflower r F ∧ (F.card : ℕ∞) = uniformMax r j := by
  classical
  have hEmpty : ¬HasSunflower r (∅ : Finset (Finset (Σ _ : ℕ, ℕ))) := by
    rintro ⟨G, hG, hGr, _⟩
    have hGe : G = ∅ := subset_empty.mp hG
    exact hr (by simpa [hGe] using hGr.symm)
  have hNonempty : Nonempty {m : ℕ∞ | ∃ F : Finset (Finset (Σ _ : ℕ, ℕ)),
      (∀ S ∈ F, S.card = j) ∧ ¬HasSunflower r F ∧ m = (F.card : ℕ∞)} :=
    ⟨⟨0, ∅, by simp, hEmpty, by simp⟩⟩
  have hMem := ENat.sSup_mem_of_nonempty_of_lt_top hfinite
  obtain ⟨F, hF, hfree, hcard⟩ := hMem
  exact ⟨F, hF, hfree, hcard.symm⟩

/-- Relabel any of the finite families onto a finite carrier. -/
theorem exists_finite_uniform_family_card {α : Type*} [DecidableEq α] {r j : ℕ}
    {F : Finset (Finset α)} (hF : ∀ S ∈ F, S.card = j) (hfree : ¬HasSunflower r F) :
    ∃ (m : ℕ) (H : Finset (Finset (Fin m))),
      (∀ S ∈ H, S.card = j) ∧ ¬HasSunflower r H ∧ H.card = F.card := by
  classical
  let U := F.biUnion id
  let m := Fintype.card U
  let encode (a : α) : Fin (m + 1) :=
    if h : a ∈ U then (Fintype.equivFin U ⟨a, h⟩).castSucc else 0
  have hinj : Set.InjOn encode (U : Set α) := by
    intro a ha b hb h
    change a ∈ U at ha
    change b ∈ U at hb
    unfold encode at h
    rw [dite_eq_left ha, dite_eq_left hb] at h
    exact congrArg Subtype.val ((Fintype.equivFin U).injective (Fin.castSucc_injective m h))
  obtain ⟨H, hH, hHfree, hHcard⟩ := relabel_uniform_family hF hfree encode hinj
  exact ⟨m + 1, H, hH, hHfree, hHcard⟩

theorem uniformMax_attained_finite {r j : ℕ} (hr : r ≠ 0) (hfinite : uniformMax r j < ⊤) :
    ∃ (m : ℕ) (F : Finset (Finset (Fin m))),
      (∀ S ∈ F, S.card = j) ∧ ¬HasSunflower r F ∧ (F.card : ℕ∞) = uniformMax r j := by
  obtain ⟨F, hF, hfree, hcard⟩ := uniformMax_attained hr hfinite
  obtain ⟨m, H, hH, hHfree, hHcard⟩ := exists_finite_uniform_family_card hF hfree
  exact ⟨m, H, hH, hHfree, by rw [hHcard, hcard]⟩

private theorem card_le_sum_uniformMax {r k : ℕ} {F : Finset (Finset (Σ _ : ℕ, ℕ))}
    (hrank : ∀ S ∈ F, S.card ≤ k) (hfree : ¬HasSunflower r F) :
    (F.card : ℕ∞) ≤ ∑ j ∈ range (k + 1), uniformMax r j := by
  classical
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (k + 1))
    (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (hrank S hS))), Nat.cast_sum]
  apply sum_le_sum
  intro j _
  apply le_sSup
  refine ⟨F.filter (fun S => S.card = j), fun S hS => (mem_filter.mp hS).2, ?_, rfl⟩
  rintro ⟨G, hG, hr, hK⟩
  exact hfree ⟨G, hG.trans (filter_subset _ _), hr, hK⟩

/-- The valuation record is indexed only by primes at most the cutoff. -/
def primeVector (y B n : ℕ) (p : ↥(Nat.primesLE y)) : Fin (B + 1) :=
  ⟨min (n.factorization p.val) B, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The omitted coordinates are zero, so equality of prime records gives
equality of the full records used by the rough-layer lemmas. -/
theorem primeVector_eq_smallVector {y B a b : ℕ}
    (h : primeVector y B a = primeVector y B b) :
    smallVector y B a = smallVector y B b := by
  funext p
  by_cases hp : (p.val + 1).Prime
  · exact congrFun h ⟨p.val + 1, Nat.mem_primesLE.mpr ⟨p.isLt, hp⟩⟩
  · apply Fin.ext
    change min (a.factorization (p.val + 1)) B = min (b.factorization (p.val + 1)) B
    rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]

/-- An exact finite upper bound using the sum of the extremal cardinalities of all ranks
from zero through `k`. The only upper size assumptions are explicit natural powers. -/
theorem finite_upper_bound {A : Finset ℕ} {r N y B k : ℕ}
    (hA : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N)
    (hB : N < 2 ^ (B + 1)) (hk : N < (y + 1) ^ (k + 1))
    (hfree : NoEqualPairwiseGcd r A) :
    (A.card : ℕ∞) ≤ (↑(B + 1) : ℕ∞) ^ (Nat.primeCounting y) * ∑ j ∈ range (k + 1), uniformMax r j := by
  classical
  rw [card_eq_sum_card_fiberwise (f := primeVector y B) (t := univ)
    (fun _ _ => mem_univ _), Nat.cast_sum]
  calc
    _ ≤ ∑ _ : ↥(Nat.primesLE y) → Fin (B + 1), ∑ j ∈ range (k + 1), uniformMax r j := by
      apply sum_le_sum
      intro v _
      let T := A.filter fun n => primeVector y B n = v
      have hTA : T ⊆ A := filter_subset _ _
      have hTiny : ∀ n ∈ T, n ≠ 0 ∧ n < 2 ^ (B + 1) := fun n h =>
        ⟨Nat.ne_of_gt ((hA n (hTA h)).1), ((hA n (hTA h)).2).trans_lt hB⟩
      have hsmall : ∀ a ∈ T, ∀ b ∈ T, smallVector y B a = smallVector y B b :=
        fun _ ha _ hb => primeVector_eq_smallVector ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hTfree : NoEqualPairwiseGcd r T := by
        rintro ⟨G, hG, hr, hK⟩
        exact hfree ⟨G, hG.trans hTA, hr, hK⟩
      change (T.card : ℕ∞) ≤ _
      rw [← card_image_of_injOn (roughLayers_injOn hTiny hsmall)]
      apply card_le_sum_uniformMax _ (no_sunflower_in_fiber hTiny hsmall hTfree)
      rintro S hS
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hS
      by_contra! hgt
      have hn' := (Nat.pow_le_pow_right (Nat.succ_pos y) hgt).trans
        (pow_card_roughLayers_le y (hTiny n hn).1)
      exact hk.not_ge (hn'.trans (hA n (hTA hn)).2)
    _ = _ := by simp [nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]

/-- Discard the prime count only at the asymptotic step. -/
theorem finite_upper_bound_relaxed {A : Finset ℕ} {r N y B k : ℕ}
    (hA : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N)
    (hB : N < 2 ^ (B + 1)) (hk : N < (y + 1) ^ (k + 1))
    (hfree : NoEqualPairwiseGcd r A) :
    (A.card : ℕ∞) ≤ (↑(B + 1) : ℕ∞) ^ y * ∑ j ∈ range (k + 1), uniformMax r j := by
  have hπ : Nat.primeCounting y ≤ y := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE y ⊆ Icc 1 y := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
    simpa using card_le_card hsub
  apply (finite_upper_bound hA hB hk hfree).trans
  exact mul_le_mul_left (pow_le_pow_right₀ (by simp : (1 : ℕ∞) ≤ ↑(B + 1)) hπ) _

/-- The proposed prime cutoff, rounded down for use with the natural prime labels. -/
noncomputable def cutoff (N : ℕ) : ℕ :=
  ⌊Real.log N / Real.log (Real.log N) ^ 3⌋₊

private theorem natLog_mul_log_le {N a : ℕ} (hN : N ≠ 0) (ha : a ≠ 0) :
    (Nat.log a N : ℝ) * Real.log a ≤ Real.log N := by
  rw [← Real.log_pow]
  apply Real.log_le_log
  · exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero ha) _
  · exact_mod_cast Nat.pow_log_le_self a hN

private theorem log_card_le_of_uniform_le_pow {A : Finset ℕ} {r N y B k : ℕ} {b : ℝ}
    (hA : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N) (hAne : A.Nonempty)
    (hB : N < 2 ^ (B + 1)) (hk : N < (y + 1) ^ (k + 1))
    (hfree : NoEqualPairwiseGcd r A) (hb : 1 ≤ b)
    (hMfinite : ∀ j, uniformMax r j < ⊤)
    (hMpow : ∀ j, ((uniformMax r j).toNat : ℝ) ≤ b ^ j) :
    Real.log A.card ≤ (y : ℝ) * Real.log (B + 1) + Real.log (k + 1) + k * Real.log b := by
  have hAR := finite_upper_bound_relaxed hA hB hk hfree
  have hCast (j : ℕ) : (↑(uniformMax r j).toNat : ℕ∞) = uniformMax r j :=
    ENat.natCast_toNat_eq_self.mpr (hMfinite j).ne_top
  have hSumCast : (∑ j ∈ range (k + 1), (↑(uniformMax r j).toNat : ℕ∞)) =
      ∑ j ∈ range (k + 1), uniformMax r j :=
    sum_congr rfl fun j _ => hCast j
  rw [← hSumCast, ← Nat.cast_pow, ← Nat.cast_sum, ← Nat.cast_mul, ENat.natCast_le_natCast] at hAR
  have hReal : (A.card : ℝ) ≤ (B + 1 : ℝ) ^ y * ∑ j ∈ range (k + 1),
      ((uniformMax r j).toNat : ℝ) := by exact_mod_cast hAR
  have hSum : ∑ j ∈ range (k + 1), ((uniformMax r j).toNat : ℝ) ≤ (k + 1 : ℝ) * b ^ k := by
    calc
      _ ≤ ∑ _ ∈ range (k + 1), b ^ k := by
        refine sum_le_sum fun j hj => (hMpow j).trans ?_
        exact pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_succ]
  have hPowB : (0 : ℝ) < (B + 1 : ℝ) ^ y := pow_pos (by positivity) _
  have hPowb : (0 : ℝ) < b ^ k := pow_pos (zero_lt_one.trans_le hb) _
  have hResult := Real.log_le_log (show (0 : ℝ) < A.card by exact_mod_cast hAne.card_pos)
    (hReal.trans (mul_le_mul_of_nonneg_left hSum hPowB.le))
  rw [Real.log_mul hPowB.ne' (mul_ne_zero (by positivity) hPowb.ne'),
    Real.log_mul (by positivity) hPowb.ne', Real.log_pow, Real.log_pow, ← add_assoc] at hResult
  exact hResult

/-- An elementary envelope for the normalized logarithm using the sharp cutoff.
The denominator requires a sufficiently large size parameter. -/
theorem normalized_log_card_le {A : Finset ℕ} {r N : ℕ} {b : ℝ}
    (hA : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N) (hAne : A.Nonempty)
    (hfree : NoEqualPairwiseGcd r A) (hb : 1 ≤ b)
    (hMfinite : ∀ j, uniformMax r j < ⊤)
    (hMpow : ∀ j, ((uniformMax r j).toNat : ℝ) ≤ b ^ j)
    (hL : 1 ≤ Real.log N) (hl : 1 ≤ Real.log (Real.log N))
    (hd : 1 ≤ Real.log (Real.log N) - 3 * Real.log (Real.log (Real.log N))) :
    let L := Real.log N
    let l := Real.log L
    let D := 1 / Real.log 2 + 1
    Real.log A.card * l / L ≤
      1 / l + Real.log D / l ^ 2 + (l + Real.log 2) * l / L +
        Real.log b / (1 - 3 * (Real.log l / l)) := by
  dsimp only
  let L := Real.log N
  let l := Real.log L
  let d := l - 3 * Real.log l
  let D := 1 / Real.log 2 + 1
  let y := cutoff N
  let k := Nat.log (y + 1) N
  let B := Nat.log 2 N
  change Real.log A.card * l / L ≤
    1 / l + Real.log D / l ^ 2 + (l + Real.log 2) * l / L +
      Real.log b / (1 - 3 * (Real.log l / l))
  change 1 ≤ L at hL
  change 1 ≤ l at hl
  change 1 ≤ d at hd
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hN0 : N ≠ 0 := by intro h; simp [L, h] at hL; linarith
  have hyy : L / l ^ 3 < (y + 1 : ℝ) := Nat.lt_floor_add_one _
  have hy : (y : ℝ) ≤ L / l ^ 3 := Nat.floor_le (by positivity)
  have hlogy : d ≤ Real.log (y + 1 : ℝ) := by
    have h := Real.log_lt_log (by positivity : 0 < L / l^3) hyy
    rw [Real.log_div hL'.ne' (pow_ne_zero _ hl'.ne'), Real.log_pow] at h
    simpa [d, l] using h.le
  have hy' : 1 < y + 1 := by
    by_contra! h
    have hyzero : y = 0 := by omega
    simp [hyzero] at hlogy
    exact hd'.not_ge hlogy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBD : (B + 1 : ℝ) ≤ D * L := by
    have h := natLog_mul_log_le hN0 (by decide : (2 : ℕ) ≠ 0)
    norm_num at h
    have hh : (B : ℝ) ≤ L / Real.log 2 := (le_div_iff₀ hlog2).mpr h
    calc
      _ ≤ L / Real.log 2 + 1 := add_le_add hh le_rfl
      _ ≤ L / Real.log 2 + L := add_le_add le_rfl hL
      _ = _ := by dsimp [D]; ring
  have hkN : (k : ℝ) ≤ L / d := by
    apply (le_div_iff₀ hd').mpr
    exact (mul_le_mul_of_nonneg_left hlogy (by positivity)).trans
      (by simpa using natLog_mul_log_le hN0 (Nat.succ_ne_zero y))
  have hkL : (k : ℝ) ≤ L := hkN.trans (div_le_self hL'.le hd)
  have hD : 0 < D := by dsimp [D]; positivity
  have hlogB : Real.log (B + 1 : ℝ) ≤ l + Real.log D := by
    have h := Real.log_le_log (by positivity) hBD
    simpa [Real.log_mul hD.ne' hL'.ne', l, add_comm] using h
  have hlogk : Real.log (k + 1 : ℝ) ≤ l + Real.log 2 := by
    have h := Real.log_le_log (by positivity : 0 < (k + 1 : ℝ))
      (show (k + 1 : ℝ) ≤ 2 * L by linarith)
    simpa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL'.ne', l, add_comm] using h
  have h₁ : (y : ℝ) * Real.log (B + 1) * l / L ≤ 1 / l + Real.log D / l ^ 2 := by
    calc
      _ ≤ (L / l ^ 3) * (l + Real.log D) * l / L := by
        apply div_le_div_of_nonneg_right _ hL'.le
        apply mul_le_mul_of_nonneg_right _ hl'.le
        exact mul_le_mul hy hlogB
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])) (by positivity)
      _ = _ := by field_simp
  have h₂ : Real.log (k + 1 : ℝ) * l / L ≤ (l + Real.log 2) * l / L := by gcongr
  have h₃ : (k : ℝ) * Real.log b * l / L ≤ Real.log b / (1 - 3 * (Real.log l / l)) := by
    calc
      _ ≤ L / d * Real.log b * l / L := by gcongr; exact Real.log_nonneg hb
      _ = _ := by
        have hh : 1 - 3 * (Real.log l / l) = d / l := by dsimp [d]; field_simp
        rw [hh]
        field_simp
  have h := log_card_le_of_uniform_le_pow hA hAne
    (Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) N)
    (Nat.lt_pow_succ_log_self hy' N) hfree hb hMfinite hMpow
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hl'.le) hL'.le
  rw [add_mul, add_mul, add_div, add_div] at hm
  exact hm.trans (add_le_add (add_le_add h₁ h₂) h₃)

open Filter Asymptotics
open scoped Topology

/-- Every admissible base yields the same base, with coefficient one, in the normalized
upper rate of all equal-gcd-free families. -/
theorem eventually_sharp_upper_bound {r : ℕ} {b ε : ℝ}
    (hb : 1 ≤ b) (hε : 0 < ε) (hMfinite : ∀ j, uniformMax r j < ⊤)
    (hMpow : ∀ j, ((uniformMax r j).toNat : ℝ) ≤ b ^ j) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, (∀ n ∈ A, 1 ≤ n ∧ n ≤ N) →
      A.Nonempty → NoEqualPairwiseGcd r A →
      Real.log A.card * Real.log (Real.log N) / Real.log N < Real.log b + ε := by
  let L (N : ℕ) := Real.log N
  let l (N : ℕ) := Real.log (L N)
  let D := 1 / Real.log 2 + 1
  let E (N : ℕ) := 1 - 3 * (Real.log (l N) / l N)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp hL
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto fun _ h => by simp [h]).mp Real.isLittleO_log_id_atTop
  have hlogSq : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto fun _ h => by simp [h]).mp Real.isLittleO_pow_log_id_atTop
  have hE : Tendsto E atTop (𝓝 1) := by
    simpa [E] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hlog.comp hl).const_mul 3)
  have h₁ : Tendsto (fun N => 1 / l N + Real.log D / (l N) ^ 2) atTop (𝓝 0) := by
    have hp : Tendsto (fun N => l N ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hl
    simpa using (hl.const_div_atTop 1).add (hp.const_div_atTop (Real.log D))
  have h₂ : Tendsto (fun N => (l N + Real.log 2) * l N / L N) atTop (𝓝 0) := by
    have hsum := (hlogSq.comp hL).add ((hlog.comp hL).const_mul (Real.log 2))
    have hsum' : Tendsto (fun N => (l N)^2 / L N + Real.log 2 * (l N / L N)) atTop (𝓝 0) :=
      by simpa [l, Function.comp_def] using hsum
    exact hsum'.congr (fun N => by ring)
  have h₃ : Tendsto (fun N => Real.log b / E N) atTop (𝓝 (Real.log b)) := by
    have h := (tendsto_const_nhds (x := Real.log b)).div hE one_ne_zero
    rw [div_one] at h
    exact h
  have hTot : Tendsto (fun N => 1 / l N + Real.log D / (l N) ^ 2 +
      (l N + Real.log 2) * l N / L N + Real.log b / E N) atTop (𝓝 (Real.log b)) := by
    simpa using (h₁.add h₂).add h₃
  filter_upwards [hL.eventually_ge_atTop 1, hl.eventually_ge_atTop 2,
    hE.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hTot.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with N hLN hlN hEN hTotN
  have hlN' : 1 ≤ l N := by linarith
  have hd : 1 ≤ l N - 3 * Real.log (l N) := by
    have hl0 : 0 < l N := by linarith
    change (1 / 2 : ℝ) < 1 - 3 * (Real.log (l N) / l N) at hEN
    have hh : Real.log (l N) / l N < 1 / 6 := by linarith
    have hh' := (div_lt_iff₀ hl0).mp hh
    linarith
  intro A hA hAne hfree
  exact (normalized_log_card_le hA hAne hfree hb hMfinite hMpow hLN hlN' hd).trans_lt hTotN

/-- The same set of uniform roots used to define the optimal sunflower base. -/
noncomputable def uniformRoots (r : ℕ) : Set ℝ :=
  {x | ∃ j : ℕ, j ≠ 0 ∧ x = ((uniformMax r j).toNat : ℝ) ^ ((j : ℝ)⁻¹)}

noncomputable def optimalBase (r : ℕ) : ℝ := sSup (uniformRoots r)

private theorem uniformMax_zero_le_one (r : ℕ) : uniformMax r 0 ≤ 1 := by
  apply sSup_le
  rintro _ ⟨F, hF, _, rfl⟩
  rw [← Nat.cast_one, ENat.natCast_le_natCast, card_le_one]
  intro S hS T hT
  rw [card_eq_zero.mp (hF S hS), card_eq_zero.mp (hF T hT)]

private theorem one_le_optimalBase {r : ℕ} (hr : 2 ≤ r)
    (hMfinite : ∀ j, uniformMax r j < ⊤) (hBounded : BddAbove (uniformRoots r)) :
    1 ≤ optimalBase r := by
  let S : Finset (Σ _ : ℕ, ℕ) := {⟨0, 0⟩}
  let F : Finset (Finset (Σ _ : ℕ, ℕ)) := {S}
  have hFone : F.card = 1 := by simp [F]
  have hF : ¬HasSunflower r F := by
    rintro ⟨G, hGF, hGr, _⟩
    have h := card_le_card hGF
    omega
  have hM := card_le_uniformMax (j := 1) (F := F) (fun T hT => by
    have h := mem_singleton.mp hT
    simp [h, S]) hF
  have hM' : (1 : ℕ) ≤ (uniformMax r 1).toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat_eq_self.mpr (hMfinite 1).ne_top]
    simpa [hFone] using hM
  have hIn : ((uniformMax r 1).toNat : ℝ) ∈ uniformRoots r := by
    refine ⟨1, one_ne_zero, ?_⟩
    simp
  exact (by exact_mod_cast hM' : (1 : ℝ) ≤ (uniformMax r 1).toNat).trans
    (le_csSup hBounded hIn)

private theorem uniformMax_le_optimalBase_pow {r : ℕ}
    (hMfinite : ∀ j, uniformMax r j < ⊤) (hBounded : BddAbove (uniformRoots r))
    (j : ℕ) : ((uniformMax r j).toNat : ℝ) ≤ optimalBase r ^ j := by
  by_cases hj : j = 0
  · subst j
    have hM : (uniformMax r 0).toNat ≤ 1 := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat_eq_self.mpr (hMfinite 0).ne_top, Nat.cast_one]
      exact uniformMax_zero_le_one r
    simpa using (by exact_mod_cast hM : ((uniformMax r 0).toNat : ℝ) ≤ 1)
  let x : ℝ := ((uniformMax r j).toNat : ℝ)
  have hx : x ^ ((j : ℝ)⁻¹) ≤ optimalBase r := le_csSup hBounded ⟨j, hj, rfl⟩
  calc
    x = (x ^ ((j : ℝ)⁻¹)) ^ j := (Real.rpow_inv_natCast_pow (by positivity) hj).symm
    _ ≤ optimalBase r ^ j := pow_le_pow_left₀ (by positivity) hx _

/-- If the uniform extremal numbers and their positive-rank roots are bounded as in the
fixed-petal exponential sunflower theorem, the resulting upper rate is at the optimal base. -/
theorem eventually_upper_bound_at_optimalBase {r : ℕ} {ε : ℝ}
    (hr : 2 ≤ r) (hε : 0 < ε)
    (hMfinite : ∀ j, uniformMax r j < ⊤) (hBounded : BddAbove (uniformRoots r)) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, (∀ n ∈ A, 1 ≤ n ∧ n ≤ N) →
      A.Nonempty → NoEqualPairwiseGcd r A →
      Real.log A.card * Real.log (Real.log N) / Real.log N < Real.log (optimalBase r) + ε := by
  have hb := one_le_optimalBase hr hMfinite hBounded
  exact eventually_sharp_upper_bound hb hε hMfinite (uniformMax_le_optimalBase_pow hMfinite hBounded)

#print axioms roughLayers_gcd
#print axioms pow_card_roughLayers_le
#print axioms no_sunflower_in_fiber
#print axioms card_le_uniformMax
#print axioms uniformMax_attained
#print axioms exists_finite_uniform_family_card
#print axioms uniformMax_attained_finite
#print axioms finite_upper_bound
#print axioms finite_upper_bound_relaxed
#print axioms normalized_log_card_le
#print axioms eventually_sharp_upper_bound
#print axioms eventually_upper_bound_at_optimalBase

end Erdos535ValuationLayers
