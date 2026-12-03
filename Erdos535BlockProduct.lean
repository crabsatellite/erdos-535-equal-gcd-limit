import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting

/-! The finite disjoint-block construction in the lower bound for Erdős (1964), (8).
H. L. Abbott, *Some remarks on a combinatorial theorem of Erdős and Rado* (1966),
Theorem 1 and the proof of (7), used this product and prime embedding.
DOI: 10.4153/CMB-1966-019-1. -/

namespace Erdos535Limit

open Finset

variable {α : Type*} [DecidableEq α]

/-- The pairwise-intersection condition from `OAI.Combinatorics.Sunflower.erdosRadoSunflower`. -/
def HasSunflower (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
    ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

private def taggedUnion {t : ℕ} (A : Fin t → Finset α) : Finset (Σ _ : Fin t, α) :=
  univ.sigma A

omit [DecidableEq α] in
private theorem taggedUnion_injective {t : ℕ} :
    Function.Injective (taggedUnion (α := α) (t := t)) := by
  intro A B h
  funext i
  ext a
  have hmem := congrArg (fun S : Finset (Σ _ : Fin t, α) => (⟨i, a⟩ : Σ _ : Fin t, α) ∈ S) h
  simpa [taggedUnion] using hmem

private noncomputable def slice {t : ℕ} (i : Fin t) (A : Finset (Σ _ : Fin t, α)) : Finset α :=
  A.preimage (fun a => ⟨i, a⟩) (fun _ _ _ _ h => congrArg Sigma.snd h)

omit [DecidableEq α] in
@[simp] private theorem mem_slice {t : ℕ} {i : Fin t} {a : α} {A : Finset (Σ _ : Fin t, α)} :
    a ∈ slice i A ↔ (⟨i, a⟩ : Σ _ : Fin t, α) ∈ A :=
  mem_preimage

omit [DecidableEq α] in
@[simp] private theorem slice_taggedUnion {t : ℕ} (i : Fin t) (A : Fin t → Finset α) :
    slice i (taggedUnion A) = A i := by
  ext a
  simp [taggedUnion]

@[simp] private theorem slice_inter {t : ℕ} (i : Fin t) (A B : Finset (Σ _ : Fin t, α)) :
    slice i (A ∩ B) = slice i A ∩ slice i B := by
  ext a
  simp

private theorem equal_of_repeated_block {ι : Type*} {G : Finset ι}
    {f : ι → Finset α} {k : ℕ} {K : Finset α}
    (hcard : ∀ x ∈ G, (f x).card = k)
    (hinter : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → f x ∩ f y = K)
    {a b : ι} (ha : a ∈ G) (hb : b ∈ G) (hab : a ≠ b) (h : f a = f b) :
    ∀ x ∈ G, f x = f a := by
  have hK : K = f a := by simpa [← h] using (hinter a ha b hb hab).symm
  intro x hx
  by_cases hxa : x = a
  · rw [hxa]
  · apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [← hK, ← hinter x hx a ha hxa]
      exact inter_subset_left
    · rw [hcard a ha, hcard x hx]

/-- Disjoint tagged copies of `F` encode every `t`-tuple of members of `F`. -/
def blockProduct (F : Finset (Finset α)) (t : ℕ) : Finset (Finset (Σ _ : Fin t, α)) :=
  univ.map ⟨fun A : Fin t → F => taggedUnion fun i => (A i).val, by
    intro A B h
    have h' := taggedUnion_injective h
    funext i
    exact Subtype.ext (congrFun h' i)⟩

omit [DecidableEq α] in
@[simp] theorem blockProduct_card (F : Finset (Finset α)) (t : ℕ) :
    (blockProduct F t).card = F.card ^ t := by
  rw [blockProduct, card_map, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

omit [DecidableEq α] in
private theorem mem_blockProduct {F : Finset (Finset α)} {t : ℕ}
    {A : Finset (Σ _ : Fin t, α)} :
    A ∈ blockProduct F t ↔ ∃ a : Fin t → F, A = taggedUnion fun i => (a i).val := by
  unfold blockProduct
  simp only [mem_map, mem_univ, true_and, eq_comm]
  rfl

omit [DecidableEq α] in
theorem blockProduct_uniform {F : Finset (Finset α)} {k t : ℕ}
    (hF : ∀ A ∈ F, A.card = k) {A : Finset (Σ _ : Fin t, α)} (hA : A ∈ blockProduct F t) :
    A.card = k * t := by
  obtain ⟨a, rfl⟩ := mem_blockProduct.mp hA
  simp [taggedUnion, card_sigma, fun i => hF (a i).val (a i).property, Nat.mul_comm]

/-- A repeated coordinate on a sunflower in the block product is constant throughout
that sunflower. Any coordinate that distinguishes two members therefore gives a
sunflower of the original family, with the same number of petals. -/
theorem blockProduct_sunflower_free {F : Finset (Finset α)} {k t r : ℕ}
    (hr : 2 ≤ r) (hF : ∀ A ∈ F, A.card = k) (hfree : ¬ HasSunflower r F) :
    ¬ HasSunflower r (blockProduct F t) := by
  classical
  rintro ⟨G, hG, hGr, K, hK⟩
  have hslice (A : Finset (Σ _ : Fin t, α)) (hA : A ∈ G) (i : Fin t) : slice i A ∈ F := by
    obtain ⟨a, rfl⟩ := mem_blockProduct.mp (hG hA)
    rw [slice_taggedUnion]
    exact (a i).property
  have hpair (i : Fin t) (A : Finset (Σ _ : Fin t, α)) (hA : A ∈ G)
      (B : Finset (Σ _ : Fin t, α)) (hB : B ∈ G) (hne : A ≠ B) :
      slice i A ∩ slice i B = slice i K := by rw [← slice_inter, hK A hA B hB hne]
  obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  obtain ⟨i, hi⟩ : ∃ i, slice i A ≠ slice i B := by
    by_contra! h
    apply hne
    ext ⟨i, a⟩
    simpa only [mem_slice] using (show a ∈ slice i A ↔ a ∈ slice i B by rw [h i])
  have hInj : Set.InjOn (slice i) (G : Set (Finset (Σ _ : Fin t, α))) := by
    intro X hX Y hY heq
    by_contra! hXY
    have hc := equal_of_repeated_block (G := G) (f := slice i)
      (fun P hP => hF _ (hslice P hP i)) (hpair i) hX hY hXY heq
    exact hi ((hc A hA).trans (hc B hB).symm)
  apply hfree
  refine ⟨G.image (slice i), ?_, (card_image_of_injOn hInj).trans hGr, slice i K, ?_⟩
  · rintro _ hx
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
    exact hslice X hX i
  · intro a ha b hb hab
    obtain ⟨X, hX, rfl⟩ := mem_image.mp ha
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hb
    exact hpair i X hX Y hY (fun h => hab (congrArg (slice i) h))

open scoped BigOperators

private def primeProduct (p : α → ℕ) (A : Finset α) : ℕ := ∏ a ∈ A, p a

omit [DecidableEq α] in
private theorem primeProduct_pos {p : α → ℕ} (hp : ∀ a, Nat.Prime (p a)) (A : Finset α) :
    0 < primeProduct p A := Finset.prod_pos fun a _ => (hp a).pos

omit [DecidableEq α] in
private theorem primeProduct_factorization {p : α → ℕ}
    (hp : ∀ a, Nat.Prime (p a)) (hinj : Function.Injective p) (A : Finset α) (q : ℕ) :
    (primeProduct p A).factorization q = if q ∈ A.image p then 1 else 0 := by
  rw [primeProduct, Nat.factorization_prod_apply (fun a _ => (hp a).ne_zero)]
  split_ifs with h
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    rw [Finset.sum_eq_single_of_mem a ha]
    · exact (hp a).factorization_self
    · intro b _ hba
      simp [(hp b).factorization, hinj.ne hba]
  · apply Finset.sum_eq_zero
    intro a ha
    have hpa : p a ≠ q := fun heq => h (mem_image.mpr ⟨a, ha, heq⟩)
    simp [(hp a).factorization, hpa]

private theorem primeProduct_injective {p : α → ℕ}
    (hp : ∀ a, Nat.Prime (p a)) (hinj : Function.Injective p) :
    Function.Injective (primeProduct p) := by
  intro A B hAB
  ext a
  have hm (S : Finset α) : p a ∈ S.image p ↔ a ∈ S := by
    simp [mem_image, hinj.eq_iff]
  have hv : (primeProduct p A).factorization (p a) = (primeProduct p B).factorization (p a) :=
    congrArg (fun n : ℕ => n.factorization (p a)) hAB
  simp only [primeProduct_factorization hp hinj, hm A, hm B] at hv
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp_all

private theorem primeProduct_gcd {p : α → ℕ}
    (hp : ∀ a, Nat.Prime (p a)) (hinj : Function.Injective p) (A B : Finset α) :
    (primeProduct p A).gcd (primeProduct p B) = primeProduct p (A ∩ B) := by
  have ha := (primeProduct_pos hp A).ne'
  have hb := (primeProduct_pos hp B).ne'
  apply Nat.factorization_inj (Nat.gcd_ne_zero_left ha) (primeProduct_pos hp (A ∩ B)).ne'
  ext q
  rw [Nat.factorization_gcd ha hb, Finsupp.inf_apply]
  simp only [primeProduct_factorization hp hinj, Finset.image_inter A B hinj, Finset.mem_inter]
  by_cases hA : q ∈ A.image p <;> by_cases hB : q ∈ B.image p <;> simp [hA, hB]

omit [DecidableEq α] in
private theorem primeProduct_le {p : α → ℕ} {P : ℕ} (hP : ∀ a, p a ≤ P) (A : Finset α) :
    primeProduct p A ≤ P ^ A.card := by
  rw [primeProduct, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun a _ => hP a)

/-- The finite integer lower bound when the first `m*t` primes are at most `P` and
the largest possible product of `k*t` chosen primes fits in `[1,N]`. Here `m` is
the size of the original ground set. -/
theorem exists_gcd_free_block_product [Fintype α] {F : Finset (Finset α)} {r k t N P : ℕ}
    (hr : 2 ≤ r) (hF : ∀ A ∈ F, A.card = k) (hfree : ¬ HasSunflower r F)
    (hprimes : Fintype.card α * t ≤ P.primeCounting) (hsize : P ^ (k * t) ≤ N) :
    ∃ A ⊆ Icc 1 N, A.card = F.card ^ t ∧
      ∀ S ⊆ A, S.card = r → ¬ ∃ d : ℕ, (S : Set ℕ).Pairwise (fun a b => a.gcd b = d) := by
  classical
  let X := Σ _ : Fin t, α
  let e := Fintype.equivFin X
  have hc : Fintype.card X = Fintype.card α * t := by simp [X, Fintype.card_sigma, Nat.mul_comm]
  let p (x : X) := Nat.nth Nat.Prime (e x).val
  have hp (x : X) : Nat.Prime (p x) := Nat.prime_nth_prime _
  have hi : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp
      (Fin.val_injective.comp e.injective)
  have hP (x : X) : p x ≤ P := by
    have hlt : (e x).val < P.primeCounting := (e x).isLt.trans_le (hc.trans_le hprimes)
    exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hlt)
  let G := blockProduct F t
  let encode := primeProduct p
  have he : Function.Injective encode := primeProduct_injective hp hi
  refine ⟨G.image encode, ?_, (card_image_of_injOn he.injOn).trans (blockProduct_card F t), ?_⟩
  · intro a ha
    obtain ⟨U, hU, rfl⟩ := mem_image.mp ha
    apply mem_Icc.mpr
    refine ⟨primeProduct_pos hp U, ?_⟩
    exact ((primeProduct_le hP U).trans_eq (congrArg (P ^ ·) (blockProduct_uniform hF hU))).trans hsize
  · intro S hS hSr
    rintro ⟨d, hd⟩
    let H := S.preimage encode he.injOn
    have hHS : H.image encode = S := by
      ext a
      simp only [H, Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨U, hU, rfl⟩
        exact hU
      · intro ha
        obtain ⟨U, _, hU⟩ := mem_image.mp (hS ha)
        exact ⟨U, hU ▸ ha, hU⟩
    have hHG : H ⊆ G := by
      intro U hU
      obtain ⟨V, hV, heV⟩ := mem_image.mp (hS (mem_preimage.mp hU))
      rwa [← he heV]
    have hHr : H.card = r := by rw [← hSr, ← hHS, card_image_of_injOn he.injOn]
    obtain ⟨U, hU, V, hV, hUV⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
    have hgcd {A B : Finset X} (hA : A ∈ H) (hB : B ∈ H) (hAB : A ≠ B) :
        encode (A ∩ B) = d :=
      (primeProduct_gcd hp hi A B).symm.trans (hd (mem_preimage.mp hA) (mem_preimage.mp hB) (he.ne hAB))
    apply blockProduct_sunflower_free hr hF hfree
    exact ⟨H, hHG, hHr, U ∩ V, fun A hA B hB hAB => he ((hgcd hA hB hAB).trans (hgcd hU hV hUV).symm)⟩

open Filter Real

/-- The weak Chebyshev lower bound suffices to supply any fixed multiple of
`L / log L` primes from an interval of length proportional to `L`. -/
theorem eventually_enough_primes (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop,
      c * L / log L ≤ (Nat.primeCounting ⌊C * L⌋₊ : ℝ) := by
  let C := max 1 (4 * c / log 2)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hcC : 4 * c ≤ C * log 2 := (div_le_iff₀ hlog2).mp (le_max_right _ _)
  have hxT : Tendsto (fun L : ℝ => C * L) atTop atTop := tendsto_id.const_mul_atTop hCpos
  have h2xT : Tendsto (fun L : ℝ => 2 * (C * L)) atTop atTop :=
    hxT.const_mul_atTop two_pos
  have hLogDiv : ∀ᶠ L : ℝ in atTop, log (2 * (C * L)) / (2 * (C * L)) < log 2 / 8 := by
    have ht := isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact (ht.comp h2xT).eventually (eventually_lt_nhds (div_pos hlog2 (by norm_num)))
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop C,
    hxT.eventually_ge_atTop 4, hLogDiv] with L hL hLC hx hld
  have hxpos : 0 < C * L := by linarith
  have hlogL : 0 < log L := log_pos hL
  have hlogCL : 0 < log (C * L) := log_pos (by linarith)
  have hlogCLle : log (C * L) ≤ 2 * log L := by
    rw [log_mul hCpos.ne' (zero_lt_one.trans hL).ne']
    linarith [log_le_log hCpos hLC]
  have hlogShift : log (C * L + 2) ≤ log 2 * (C * L) / 4 := by
    calc
      _ ≤ log (2 * (C * L)) := log_le_log (by linarith) (by linarith)
      _ ≤ _ := by
        have hb := (div_lt_iff₀ (mul_pos two_pos hxpos)).mp hld
        linarith
  have hnum : log 2 * (C * L) / 2 ≤ (C * L - 1) * log 2 - log (C * L + 2) := by
    nlinarith [mul_nonneg (show 0 ≤ C * L - 4 by linarith) hlog2.le]
  have hnonneg : 0 ≤ c * L / log L := div_nonneg (mul_nonneg hc (by linarith)) hlogL.le
  calc
    c * L / log L ≤ (log 2 * (C * L) / 2) / log (C * L) := by
      apply (le_div_iff₀ hlogCL).mpr
      calc
        _ ≤ (c * L / log L) * (2 * log L) := mul_le_mul_of_nonneg_left hlogCLle hnonneg
        _ = 2 * c * L := by field_simp
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcC (show 0 ≤ L by linarith)]
    _ ≤ ((C * L - 1) * log 2 - log (C * L + 2)) / log (C * L) :=
      div_le_div_of_nonneg_right hnum hlogCL.le
    _ ≤ _ := Chebyshev.pi_ge' (by linarith)

/-- For every fixed uniform sunflower-free family, the block count in the
lower-bound construction is feasible for all sufficiently large `N`. -/
theorem eventually_gcd_free_block_product [Fintype α] {F : Finset (Finset α)} {r k : ℕ}
    (hr : 2 ≤ r) (hk : 0 < k) (hF : ∀ A ∈ F, A.card = k) (hfree : ¬ HasSunflower r F)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ N : ℕ in atTop,
      ∃ A ⊆ Icc 1 N, A.card = F.card ^ ⌊θ * log N / (k * log (log N))⌋₊ ∧
        ∀ S ⊆ A, S.card = r → ¬ ∃ d : ℕ, (S : Set ℕ).Pairwise (fun a b => a.gcd b = d) := by
  let m := Fintype.card α
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  let c : ℝ := m / k
  obtain ⟨C, hC, hprimes⟩ := eventually_enough_primes c (div_nonneg (Nat.cast_nonneg _) hkpos.le)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop := tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_gt_atTop 1,
    hloglog.eventually_ge_atTop (log C / (1 - θ)), hlog.eventually hprimes] with
    N hN hL hthreshold hp
  let L := log (N : ℝ)
  let P : ℕ := ⌊C * L⌋₊
  let t : ℕ := ⌊θ * L / (k * log L)⌋₊
  change 1 < L at hL
  change log C / (1 - θ) ≤ log L at hthreshold
  change c * L / log L ≤ (P.primeCounting : ℝ) at hp
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hlogL : 0 < log L := log_pos hL
  have hrat : 0 ≤ θ * L / (k * log L) := div_nonneg (mul_nonneg hθ.le hLpos.le)
    (mul_nonneg hkpos.le hlogL.le)
  have ht : (t : ℝ) ≤ θ * L / (k * log L) := Nat.floor_le hrat
  have hmt : m * t ≤ P.primeCounting := by
    have hmtR : (m : ℝ) * t ≤ (P.primeCounting : ℝ) := by
      calc
        _ ≤ m * (θ * L / (k * log L)) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
        _ ≤ m * (L / (k * log L)) := by
          gcongr
          exact mul_le_of_le_one_left hLpos.le hθ1.le
        _ = c * L / log L := by dsimp [c]; ring
        _ ≤ _ := hp
    exact_mod_cast hmtR
  have hCL : 1 ≤ C * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hLpos.le]
  have hP : 1 ≤ P := (Nat.le_floor_iff (mul_nonneg hCpos.le hLpos.le)).mpr (by simpa using hCL)
  have hPpos : 0 < (P : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hP)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hlogP : log (P : ℝ) ≤ log C + log L := by
    rw [← log_mul hCpos.ne' hLpos.ne']
    exact log_le_log hPpos (Nat.floor_le (mul_nonneg hCpos.le hLpos.le))
  have hbudgetR : (P : ℝ) ^ (k * t) ≤ (N : ℝ) := by
    rw [← log_le_log_iff (pow_pos hPpos _) hNpos, log_pow, Nat.cast_mul]
    have hkt : (k : ℝ) * t ≤ θ * L / log L := by
      calc
        _ ≤ k * (θ * L / (k * log L)) := mul_le_mul_of_nonneg_left ht hkpos.le
        _ = θ * L / log L := by field_simp
    have hb : θ * (log C + log L) ≤ log L := by
      have hCsmall := (div_le_iff₀ (sub_pos.mpr hθ1)).mp hthreshold
      have hθC := mul_le_of_le_one_left (log_nonneg hC) hθ1.le
      linarith
    calc
      _ ≤ (θ * L / log L) * log (P : ℝ) := mul_le_mul_of_nonneg_right hkt (log_natCast_nonneg _)
      _ ≤ (θ * L / log L) * (log C + log L) :=
        mul_le_mul_of_nonneg_left hlogP (div_nonneg (mul_nonneg hθ.le hLpos.le) hlogL.le)
      _ = (L / log L) * (θ * (log C + log L)) := by ring
      _ ≤ (L / log L) * log L := mul_le_mul_of_nonneg_left hb (div_nonneg hLpos.le hlogL.le)
      _ = L := div_mul_cancel₀ L hlogL.ne'
  have hbudget : P ^ (k * t) ≤ N := by exact_mod_cast hbudgetR
  exact exists_gcd_free_block_product hr hF hfree hmt hbudget

open scoped Topology

/-- Each fixed sunflower-free family contributes its own normalized logarithmic
lower bound, with an arbitrary fractional loss `θ` in the block count. -/
theorem eventually_normalized_log_card_gt [Fintype α] {F : Finset (Finset α)} {r k : ℕ}
    (hr : 2 ≤ r) (hk : 0 < k) (hF : ∀ A ∈ F, A.card = k) (hfree : ¬ HasSunflower r F)
    {a θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ha : a < θ * log F.card / k) :
    ∀ᶠ N : ℕ in atTop,
      ∃ A ⊆ Icc 1 N, a < log A.card * log (log N) / log N ∧
        ∀ S ⊆ A, S.card = r → ¬ ∃ d : ℕ, (S : Set ℕ).Pairwise (fun a b => a.gcd b = d) := by
  let L (N : ℕ) := log (N : ℝ)
  let q (N : ℕ) := L N / log (L N)
  have hlog : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun N => log (L N) / L N) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog, ?_⟩
    filter_upwards [hlog.eventually_gt_atTop 1] with N hN
    exact div_pos (log_pos hN) (zero_lt_one.trans hN)
  have hbig : Tendsto q atTop atTop := by
    have hinv := hsmall.inv_tendsto_nhdsGT_zero
    change Tendsto (fun N => (log (L N) / L N)⁻¹) atTop atTop at hinv
    simpa only [q, inv_div] using hinv
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hT := (tendsto_nat_floor_mul_div_atTop (div_nonneg hθ.le hkR.le)).comp hbig
  have hscaled := hT.mul_const (log F.card)
  have ha' : a < (θ / k) * log F.card := ha.trans_eq (by ring)
  filter_upwards [eventually_gcd_free_block_product hr hk hF hfree hθ hθ1,
    hscaled.eventually (eventually_gt_nhds ha')] with N hN hnorm
  obtain ⟨A, hA, hcard, havoid⟩ := hN
  refine ⟨A, hA, ?_, havoid⟩
  have ht : (θ / (k : ℝ)) * q N = θ * L N / (k * log (L N)) := by dsimp [q]; ring
  change a < (↑⌊(θ / (k : ℝ)) * q N⌋₊ / q N) * log F.card at hnorm
  rw [ht] at hnorm
  rw [hcard, Nat.cast_pow, log_pow]
  refine hnorm.trans_eq ?_
  rw [div_eq_mul_inv _ (q N), show (q N)⁻¹ = log (L N) / L N from inv_div _ _]
  dsimp [L]
  ring

#print axioms blockProduct_card
#print axioms blockProduct_uniform
#print axioms blockProduct_sunflower_free
#print axioms exists_gcd_free_block_product
#print axioms eventually_enough_primes
#print axioms eventually_gcd_free_block_product
#print axioms eventually_normalized_log_card_gt

end Erdos535Limit
