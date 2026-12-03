import Erdos535Limit

/-!
# Kernel-only properties of the optimal sunflower base and uniform extremal numbers

This module formalizes the combinatorial constant results from §§1 and 4 of
`erdos535-limit.md` using only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- `uniformMax_one`: `M_r(1) = r - 1` for `r ≥ 2`;
- `sub_one_le_optimalBase`: `r - 1 ≤ b_r` whenever `optimalRate r ≠ ⊤`;
- `card_le_uniformMax_of_card_le`: dummy-element padding equates the at-most-`k`
  sunflower-free maximum with `M_r(k)`;
- `uniformMax_supermultiplicative`: Abbott's (1966) Theorem 1,
  `M_r(k + h) ≥ M_r(k) * M_r(h)`;
- `tendsto_uniformRoots_optimalBase`: Fekete's lemma giving
  `lim_{k → ∞} M_r(k)^{1/k} = b_r` whenever `optimalRate r ≠ ⊤`.
-/

open Filter Finset Real Erdos535ValuationLayers
open Erdos535Limit (optimalRate rate_le_optimalRate optimalRate_nonneg)
open scoped Topology ENat

namespace Erdos535Constants

private theorem one_le_uniformMax {r j : ℕ} (hr : 2 ≤ r) : 1 ≤ uniformMax r j := by
  let u : ℕ ↪ (Σ _ : ℕ, ℕ) :=
    ⟨fun x => ⟨x, 0⟩, fun _ _ h => congrArg Sigma.fst h⟩
  let S := (range j).map u
  have hs : S.card = j := by simp [S]
  have hf : ¬HasSunflower r {S} := by
    rintro ⟨G, hg, hcard, _⟩
    have h := card_le_card hg
    simp only [hcard, card_singleton] at h
    omega
  have hb := card_le_uniformMax (fun A hA => (mem_singleton.mp hA).symm ▸ hs) hf
  simpa using hb

/-- Any `r` distinct singletons form an `r`-sunflower with empty core, while `r - 1`
distinct singletons avoid `r`-sunflowers, so `M_r(1) = r - 1` for `r ≥ 2`. -/
theorem uniformMax_one {r : ℕ} (hr : 2 ≤ r) :
    uniformMax r 1 = ((r - 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · apply sSup_le
    rintro m ⟨F, hF, hfree, rfl⟩
    rw [ENat.natCast_le_natCast]
    by_contra! hgt
    obtain ⟨G, hGF, hGr⟩ := exists_subset_card_eq (show r ≤ F.card by omega)
    apply hfree
    refine ⟨G, hGF, hGr, ∅, ?_⟩
    intro A hA B hB hAB
    obtain ⟨a, ha⟩ := card_eq_one.mp (hF A (hGF hA))
    obtain ⟨b, hb⟩ := card_eq_one.mp (hF B (hGF hB))
    have hab : a ≠ b := fun h => hAB (by rw [ha, hb, h])
    rw [ha, hb, singleton_inter_of_notMem (by simp [hab])]
  · let f : ℕ ↪ Finset (Σ _ : ℕ, ℕ) :=
      ⟨fun i => {⟨i, 0⟩}, fun i j h => by
        have hm := congrArg (fun S : Finset (Σ _ : ℕ, ℕ) => (⟨i, 0⟩ : Σ _ : ℕ, ℕ) ∈ S) h
        simpa using hm⟩
    let F : Finset (Finset (Σ _ : ℕ, ℕ)) := (range (r - 1)).map f
    have hF : ∀ S ∈ F, S.card = 1 := by
      intro S hS
      obtain ⟨i, _, rfl⟩ := mem_map.mp hS
      change ({⟨i, 0⟩} : Finset (Σ _ : ℕ, ℕ)).card = 1
      simp
    have hfree : ¬HasSunflower r F := by
      rintro ⟨G, hGF, hGr, _⟩
      have hcard := card_le_card hGF
      simp only [F, card_map, card_range, hGr] at hcard
      omega
    have hc := card_le_uniformMax hF hfree
    simpa [F] using hc

private theorem uniform_card_le_exp_of_rate_le {r j : ℕ}
    {F : Finset (Finset (Σ _ : ℕ, ℕ))}
    (hF : ∀ S ∈ F, S.card = j) (hf : ¬HasSunflower r F) {b : ℝ}
    (hb : optimalRate r ≤ (b : EReal)) : (F.card : ℝ) ≤ exp b ^ j := by
  by_cases hj : j = 0
  · subst j
    have hc : F.card ≤ 1 := by
      apply card_le_one.mpr
      intro A hA B hB
      rw [card_eq_zero.mp (hF A hA), card_eq_zero.mp (hF B hB)]
    simpa using (show (F.card : ℝ) ≤ (1 : ℝ) by exact_mod_cast hc)
  · have h := (rate_le_optimalRate (Nat.pos_of_ne_zero hj) hF hf).trans hb
    have h' : log F.card / j ≤ b := EReal.coe_le_coe_iff.mp h
    have hj' : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    calc
      _ ≤ exp (log F.card) := le_exp_log _
      _ ≤ exp (b * j) := exp_monotone ((div_le_iff₀ hj').mp h')
      _ = _ := by rw [mul_comm, exp_nat_mul]

private theorem uniformMax_finite_of_rate_ne_top {r j : ℕ} (hr : r ≠ 0)
    (ht : optimalRate r ≠ ⊤) : uniformMax r j < ⊤ := by
  have hbot := (EReal.bot_lt_zero.trans_le (optimalRate_nonneg hr)).ne'
  let b := (optimalRate r).toReal
  have hb : optimalRate r ≤ (b : EReal) := (EReal.coe_toReal ht hbot).ge
  apply lt_of_le_of_lt _ (ENat.natCast_lt_top ⌈exp b ^ j⌉₊)
  apply sSup_le
  rintro m ⟨F, hF, hf, rfl⟩
  have hc := (uniform_card_le_exp_of_rate_le hF hf hb).trans (Nat.le_ceil _)
  have hc' : F.card ≤ ⌈exp b ^ j⌉₊ := by exact_mod_cast hc
  exact_mod_cast hc'

private theorem bddAbove_uniformRoots_of_rate_ne_top {r : ℕ} (hr : r ≠ 0)
    (ht : optimalRate r ≠ ⊤) : BddAbove (uniformRoots r) := by
  have hbot := (EReal.bot_lt_zero.trans_le (optimalRate_nonneg hr)).ne'
  let b := (optimalRate r).toReal
  have hble : optimalRate r ≤ (b : EReal) := (EReal.coe_toReal ht hbot).ge
  refine ⟨exp b, ?_⟩
  rintro x ⟨j, hj, rfl⟩
  have hfin : uniformMax r j < ⊤ := uniformMax_finite_of_rate_ne_top hr ht
  obtain ⟨F, hF, hf, hcard⟩ := uniformMax_attained hr hfin
  let M := ((uniformMax r j).toNat : ℝ)
  have hMle : M ≤ exp b ^ j := by
    have hc : (F.card : ℕ∞).toNat = (uniformMax r j).toNat := congrArg ENat.toNat hcard
    rw [ENat.toNat_natCast] at hc
    simpa [M, ← hc] using uniform_card_le_exp_of_rate_le hF hf hble
  by_cases hM0 : M = 0
  · change M ^ ((j : ℝ)⁻¹) ≤ exp b
    rw [hM0, zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hj))]
    exact (exp_pos b).le
  · have hMpos : 0 < M := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hM0)
    have hj' : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hlog := log_le_log hMpos hMle
    rw [log_pow, log_exp] at hlog
    rw [rpow_def_of_pos hMpos, ← div_eq_mul_inv]
    exact exp_monotone ((div_le_iff₀ hj').mpr (by simpa [mul_comm] using hlog))

/-- When the optimal rate is finite, the optimal sunflower base is at least `r - 1`. -/
theorem sub_one_le_optimalBase {r : ℕ} (hr : 2 ≤ r) (ht : optimalRate r ≠ ⊤) :
    ((r - 1 : ℕ) : ℝ) ≤ optimalBase r := by
  have hbdd := bddAbove_uniformRoots_of_rate_ne_top (by omega) ht
  have hmem : ((uniformMax r 1).toNat : ℝ) ∈ uniformRoots r := by
    refine ⟨1, one_ne_zero, ?_⟩
    simp
  have hval : ((uniformMax r 1).toNat : ℝ) = ((r - 1 : ℕ) : ℝ) := by
    rw [uniformMax_one hr, ENat.toNat_natCast]
  rw [← hval]
  exact le_csSup hbdd hmem

/-- Padding every set of size at most `k` with distinct private dummy elements
preserves set distinctness and pairwise intersections, so the at-most-`k`
sunflower-free extremal cardinality is bounded by `M_r(k)`. -/
theorem card_le_uniformMax_of_card_le {α : Type*} [DecidableEq α] {r k : ℕ}
    {F : Finset (Finset α)} (hsize : ∀ S ∈ F, S.card ≤ k)
    (hfree : ¬HasSunflower r F) :
    (F.card : ℕ∞) ≤ uniformMax r k := by
  classical
  let β := α ⊕ (Finset α × ℕ)
  let inlEmb : α ↪ β := ⟨Sum.inl, Sum.inl_injective⟩
  let dummyEmb (S : Finset α) : ℕ ↪ β :=
    ⟨fun i => Sum.inr (S, i), fun _ _ h => (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
  let pad (S : Finset α) : Finset β :=
    S.map inlEmb ∪ (range (k - S.card)).map (dummyEmb S)
  have hdisj (S : Finset α) :
      Disjoint (S.map inlEmb) ((range (k - S.card)).map (dummyEmb S)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨i, _, hi⟩ := mem_map.mp hy
    exact Sum.inl_ne_inr hi.symm
  have hpad_card {S : Finset α} (hS : S ∈ F) : (pad S).card = k := by
    dsimp only [pad]
    rw [card_union_of_disjoint (hdisj S), card_map, card_map, card_range]
    have hk := hsize S hS
    omega
  have hpad_inj : Set.InjOn pad (F : Set (Finset α)) := by
    intro S _ T _ hST
    ext a
    have hm := congrArg (fun X : Finset β => Sum.inl a ∈ X) hST
    simpa [pad, inlEmb, dummyEmb] using hm
  have hpad_inter {S T : Finset α} (hne : S ≠ T) :
      pad S ∩ pad T = (S ∩ T).map inlEmb := by
    ext x
    rcases x with a | ⟨U, i⟩
    · simp [pad, inlEmb, dummyEmb]
    · dsimp only [pad, inlEmb, dummyEmb]
      simp only [mem_inter, mem_union, Finset.mem_map, mem_range]
      constructor
      · rintro ⟨⟨_, _, h1⟩ | ⟨_, _, h1⟩, ⟨_, _, h2⟩ | ⟨_, _, h2⟩⟩
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd h2 Sum.inl_ne_inr
        · have hU1 := (Prod.ext_iff.mp (Sum.inr.inj h1)).1
          have hU2 := (Prod.ext_iff.mp (Sum.inr.inj h2)).1
          exact absurd (hU1.trans hU2.symm) hne
      · rintro ⟨a, _, ha⟩
        exact absurd ha Sum.inl_ne_inr
  let H := F.image pad
  have hHcard : H.card = F.card := card_image_of_injOn hpad_inj
  have hHsize : ∀ X ∈ H, X.card = k := by
    intro X hX
    obtain ⟨S, hSF, rfl⟩ := mem_image.mp hX
    exact hpad_card hSF
  have hHfree : ¬HasSunflower r H := by
    rintro ⟨G, hGH, hGr, K, hK⟩
    let T := F.filter (fun S => pad S ∈ G)
    have hTF : T ⊆ F := filter_subset _ _
    have hTimage : T.image pad = G := by
      ext X
      constructor
      · intro hX
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
        exact (mem_filter.mp hS).2
      · intro hX
        obtain ⟨S, hS, rfl⟩ := mem_image.mp (hGH hX)
        exact mem_image.mpr ⟨S, mem_filter.mpr ⟨hS, hX⟩, rfl⟩
    have hTcard : T.card = r := by
      rw [← card_image_of_injOn (fun _ ha _ hb => hpad_inj (hTF ha) (hTF hb)), hTimage, hGr]
    let K₀ : Finset α := K.preimage Sum.inl Sum.inl_injective.injOn
    apply hfree
    refine ⟨T, hTF, hTcard, K₀, ?_⟩
    intro A hA B hB hAB
    have hpadAB : pad A ≠ pad B := fun h => hAB (hpad_inj (hTF hA) (hTF hB) h)
    have hinter := hK (pad A) (mem_filter.mp hA).2 (pad B) (mem_filter.mp hB).2 hpadAB
    rw [hpad_inter hAB] at hinter
    ext a
    have hm := congrArg (fun X : Finset β => Sum.inl a ∈ X) hinter
    simpa [K₀, inlEmb] using hm
  rw [← hHcard]
  exact card_le_uniformMax hHsize hHfree

private theorem equal_of_repeated_proj {ι γ : Type*} [DecidableEq γ]
    {G : Finset ι} {f : ι → Finset γ} {k : ℕ} {K : Finset γ}
    (hcard : ∀ x ∈ G, (f x).card = k)
    (hinter : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → f x ∩ f y = K)
    {a b : ι} (ha : a ∈ G) (hb : b ∈ G) (hab : a ≠ b) (h : f a = f b) :
    ∀ x ∈ G, f x = f a := by
  have hK : K = f a := by simpa [← h] using (hinter a ha b hb hab).symm
  intro x hx
  by_cases hxa : x = a
  · rw [hxa]
  · apply (eq_of_subset_of_card_le ?_ ?_).symm
    · rw [← hK, ← hinter x hx a ha hxa]
      exact inter_subset_left
    · rw [hcard a ha, hcard x hx]

private theorem mul_card_le_uniformMax_add {r k h : ℕ} (hr : 2 ≤ r)
    {F G : Finset (Finset (Σ _ : ℕ, ℕ))}
    (hF : ∀ S ∈ F, S.card = k) (hFfree : ¬HasSunflower r F)
    (hG : ∀ T ∈ G, T.card = h) (hGfree : ¬HasSunflower r G) :
    ((F.card * G.card : ℕ) : ℕ∞) ≤ uniformMax r (k + h) := by
  classical
  let γ := Σ _ : ℕ, ℕ
  let β := γ ⊕ γ
  let inlE : γ ↪ β := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : γ ↪ β := ⟨Sum.inr, Sum.inr_injective⟩
  let combine (p : Finset γ × Finset γ) : Finset β := p.1.map inlE ∪ p.2.map inrE
  let projL (U : Finset β) : Finset γ := U.preimage Sum.inl Sum.inl_injective.injOn
  let projR (U : Finset β) : Finset γ := U.preimage Sum.inr Sum.inr_injective.injOn
  have hprojL (S T : Finset γ) : projL (combine (S, T)) = S := by
    ext x
    dsimp only [projL, combine, inlE, inrE]
    rw [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
      · cases h; exact ha
      · exact absurd h Sum.inr_ne_inl
    · intro hx
      exact Or.inl ⟨x, hx, rfl⟩
  have hprojR (S T : Finset γ) : projR (combine (S, T)) = T := by
    ext x
    dsimp only [projR, combine, inlE, inrE]
    rw [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
      · exact absurd h Sum.inl_ne_inr
      · cases h; exact hb
    · intro hx
      exact Or.inr ⟨x, hx, rfl⟩
  have hcomb_inj : Function.Injective combine := by
    intro p q hpq
    ext1
    · have hl := congrArg projL hpq
      simpa [hprojL] using hl
    · have hr' := congrArg projR hpq
      simpa [hprojR] using hr'
  have hdisj (S T : Finset γ) : Disjoint (S.map inlE) (T.map inrE) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, hb⟩ := mem_map.mp hy
    exact Sum.inl_ne_inr hb.symm
  let H := (F ×ˢ G).image combine
  have hHcard : H.card = F.card * G.card := by
    rw [card_image_of_injective _ hcomb_inj, card_product]
  have hHsize : ∀ U ∈ H, U.card = k + h := by
    intro U hU
    obtain ⟨⟨S, T⟩, hST, rfl⟩ := mem_image.mp hU
    obtain ⟨hSF, hTG⟩ := mem_product.mp hST
    dsimp only [combine]
    rw [card_union_of_disjoint (hdisj S T), card_map, card_map, hF S hSF, hG T hTG]
  have hHfree : ¬HasSunflower r H := by
    rintro ⟨M, hMH, hMr, K, hK⟩
    have hML_mem : ∀ U ∈ M, projL U ∈ F := by
      intro U hU
      obtain ⟨⟨S, T⟩, hST, rfl⟩ := mem_image.mp (hMH hU)
      rw [hprojL]
      exact (mem_product.mp hST).1
    have hMR_mem : ∀ U ∈ M, projR U ∈ G := by
      intro U hU
      obtain ⟨⟨S, T⟩, hST, rfl⟩ := mem_image.mp (hMH hU)
      rw [hprojR]
      exact (mem_product.mp hST).2
    have hprojL_inter {U V : Finset β} : projL (U ∩ V) = projL U ∩ projL V := by
      ext x
      simp [projL]
    have hprojR_inter {U V : Finset β} : projR (U ∩ V) = projR U ∩ projR V := by
      ext x
      simp [projR]
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (show 1 < M.card by omega)
    have hsplit : projL A ≠ projL B ∨ projR A ≠ projR B := by
      by_contra! heq
      obtain ⟨⟨SA, TA⟩, _, hAeq⟩ := mem_image.mp (hMH hA)
      obtain ⟨⟨SB, TB⟩, _, hBeq⟩ := mem_image.mp (hMH hB)
      have hL : SA = SB := by simpa [← hAeq, ← hBeq, hprojL] using heq.1
      have hR : TA = TB := by simpa [← hAeq, ← hBeq, hprojR] using heq.2
      exact hAB (by rw [← hAeq, ← hBeq, hL, hR])
    rcases hsplit with hneL | hneR
    · have hInj : Set.InjOn projL (M : Set (Finset β)) := by
        intro X hX Y hY heq
        by_contra! hXY
        have hpair : ∀ U ∈ M, ∀ V ∈ M, U ≠ V → projL U ∩ projL V = projL K := by
          intro U hU V hV hUV
          rw [← hprojL_inter, hK U hU V hV hUV]
        have hc := equal_of_repeated_proj (fun U hU => hF _ (hML_mem U hU)) hpair
          hX hY hXY heq
        exact hneL ((hc A hA).trans (hc B hB).symm)
      apply hFfree
      refine ⟨M.image projL, ?_, (card_image_of_injOn hInj).trans hMr, projL K, ?_⟩
      · intro S hS
        obtain ⟨U, hU, rfl⟩ := mem_image.mp hS
        exact hML_mem U hU
      · intro S hS T hT hST
        obtain ⟨U, hU, rfl⟩ := mem_image.mp hS
        obtain ⟨V, hV, rfl⟩ := mem_image.mp hT
        have hUV : U ≠ V := fun h => hST (congrArg projL h)
        rw [← hprojL_inter, hK U hU V hV hUV]
    · have hInj : Set.InjOn projR (M : Set (Finset β)) := by
        intro X hX Y hY heq
        by_contra! hXY
        have hpair : ∀ U ∈ M, ∀ V ∈ M, U ≠ V → projR U ∩ projR V = projR K := by
          intro U hU V hV hUV
          rw [← hprojR_inter, hK U hU V hV hUV]
        have hc := equal_of_repeated_proj (fun U hU => hG _ (hMR_mem U hU)) hpair
          hX hY hXY heq
        exact hneR ((hc A hA).trans (hc B hB).symm)
      apply hGfree
      refine ⟨M.image projR, ?_, (card_image_of_injOn hInj).trans hMr, projR K, ?_⟩
      · intro T hT
        obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
        exact hMR_mem U hU
      · intro S hS T hT hST
        obtain ⟨U, hU, rfl⟩ := mem_image.mp hS
        obtain ⟨V, hV, rfl⟩ := mem_image.mp hT
        have hUV : U ≠ V := fun h => hST (congrArg projR h)
        rw [← hprojR_inter, hK U hU V hV hUV]
  rw [← hHcard]
  exact card_le_uniformMax hHsize hHfree

private theorem uniformMax_eq_top_imp_exists {r j : ℕ}
    (htop : uniformMax r j = ⊤) (N : ℕ) :
    ∃ F : Finset (Finset (Σ _ : ℕ, ℕ)),
      (∀ S ∈ F, S.card = j) ∧ ¬HasSunflower r F ∧ N < F.card := by
  by_contra! hle
  have hle' : uniformMax r j ≤ (N : ℕ∞) := by
    apply sSup_le
    rintro m ⟨F, hF, hfree, rfl⟩
    exact ENat.natCast_le_natCast.mpr (hle F hF hfree)
  rw [htop] at hle'
  exact absurd hle' (not_le_of_gt (ENat.natCast_lt_top N))

private theorem eq_top_of_forall_nat_lt {x : ℕ∞} (h : ∀ N : ℕ, (N : ℕ∞) < x) : x = ⊤ := by
  by_contra hne
  have hlt := h x.toNat
  rw [ENat.natCast_toNat_eq_self.mpr hne] at hlt
  exact lt_irrefl _ hlt

/-- Abbott (1966), Theorem 1: `M_r(k) * M_r(h) ≤ M_r(k + h)`. -/
theorem uniformMax_supermultiplicative {r k h : ℕ} (hr : 2 ≤ r) :
    uniformMax r k * uniformMax r h ≤ uniformMax r (k + h) := by
  have hr0 : r ≠ 0 := by omega
  by_cases htk : uniformMax r k = ⊤
  · have htop : uniformMax r (k + h) = ⊤ := by
      apply eq_top_of_forall_nat_lt
      intro N
      obtain ⟨F, hF, hFfree, hFN⟩ := uniformMax_eq_top_imp_exists htk N
      let u : ℕ ↪ (Σ _ : ℕ, ℕ) := ⟨fun x => ⟨x, 0⟩, fun _ _ e => congrArg Sigma.fst e⟩
      let S₀ := (range h).map u
      have hG : ∀ T ∈ ({S₀} : Finset (Finset (Σ _ : ℕ, ℕ))), T.card = h := by
        intro T hT
        rw [mem_singleton.mp hT]
        simp [S₀]
      have hGfree : ¬HasSunflower r ({S₀} : Finset (Finset (Σ _ : ℕ, ℕ))) := by
        rintro ⟨M, hM, hMr, _⟩
        have hc := card_le_card hM
        simp only [hMr, card_singleton] at hc
        omega
      have hm := mul_card_le_uniformMax_add hr hF hFfree hG hGfree
      simp only [card_singleton, mul_one] at hm
      exact (ENat.natCast_lt_natCast.mpr hFN).trans_le hm
    rw [htop]
    exact le_top
  · by_cases hth : uniformMax r h = ⊤
    · have htop : uniformMax r (k + h) = ⊤ := by
        apply eq_top_of_forall_nat_lt
        intro N
        obtain ⟨G, hG, hGfree, hGN⟩ := uniformMax_eq_top_imp_exists hth N
        let u : ℕ ↪ (Σ _ : ℕ, ℕ) := ⟨fun x => ⟨x, 0⟩, fun _ _ e => congrArg Sigma.fst e⟩
        let S₀ := (range k).map u
        have hF : ∀ S ∈ ({S₀} : Finset (Finset (Σ _ : ℕ, ℕ))), S.card = k := by
          intro S hS
          rw [mem_singleton.mp hS]
          simp [S₀]
        have hFfree : ¬HasSunflower r ({S₀} : Finset (Finset (Σ _ : ℕ, ℕ))) := by
          rintro ⟨M, hM, hMr, _⟩
          have hc := card_le_card hM
          simp only [hMr, card_singleton] at hc
          omega
        have hm := mul_card_le_uniformMax_add hr hF hFfree hG hGfree
        simp only [card_singleton, one_mul] at hm
        exact (ENat.natCast_lt_natCast.mpr hGN).trans_le hm
      rw [htop]
      exact le_top
    · obtain ⟨F, hF, hFfree, hFcard⟩ := uniformMax_attained hr0 (lt_top_iff_ne_top.mpr htk)
      obtain ⟨G, hG, hGfree, hGcard⟩ := uniformMax_attained hr0 (lt_top_iff_ne_top.mpr hth)
      rw [← hFcard, ← hGcard, ← Nat.cast_mul]
      exact mul_card_le_uniformMax_add hr hF hFfree hG hGfree

/-- Finite `ℕ`-valued version of Abbott's supermultiplicativity when `optimalRate r ≠ ⊤`. -/
theorem uniformMax_toNat_supermultiplicative {r k h : ℕ} (hr : 2 ≤ r)
    (ht : optimalRate r ≠ ⊤) :
    (uniformMax r k).toNat * (uniformMax r h).toNat ≤ (uniformMax r (k + h)).toNat := by
  have hr0 : r ≠ 0 := by omega
  have hfk := (uniformMax_finite_of_rate_ne_top (j := k) hr0 ht).ne_top
  have hfh := (uniformMax_finite_of_rate_ne_top (j := h) hr0 ht).ne_top
  have hfkh := (uniformMax_finite_of_rate_ne_top (j := k + h) hr0 ht).ne_top
  rw [← ENat.natCast_le_natCast, Nat.cast_mul, ENat.natCast_toNat_eq_self.mpr hfk,
    ENat.natCast_toNat_eq_self.mpr hfh, ENat.natCast_toNat_eq_self.mpr hfkh]
  exact uniformMax_supermultiplicative hr

private theorem uniformMax_toNat_pow_le_mul {r m : ℕ} (hr : 2 ≤ r)
    (ht : optimalRate r ≠ ⊤) (q : ℕ) :
    (uniformMax r m).toNat ^ q ≤ (uniformMax r (q * m)).toNat := by
  induction q with
  | zero =>
    have h1 := one_le_uniformMax (r := r) (j := 0) hr
    have hf0 := (uniformMax_finite_of_rate_ne_top (j := 0) (by omega) ht).ne_top
    have h1' : 1 ≤ (uniformMax r 0).toNat := by
      simpa [ENat.natCast_toNat_eq_self.mpr hf0] using ENat.toNat_le_toNat h1 hf0
    simpa using h1'
  | succ q ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ ih).trans (uniformMax_toNat_supermultiplicative hr ht)

private theorem uniformMax_toNat_pow_div_le {r m k : ℕ} (hr : 2 ≤ r)
    (ht : optimalRate r ≠ ⊤) (_hm : 0 < m) :
    (uniformMax r m).toNat ^ (k / m) ≤ (uniformMax r k).toNat := by
  have hdiv : k / m * m + k % m = k := by rw [mul_comm]; exact Nat.div_add_mod k m
  have h1rem : 1 ≤ (uniformMax r (k % m)).toNat := by
    have hf := (uniformMax_finite_of_rate_ne_top (j := k % m) (by omega) ht).ne_top
    simpa [ENat.natCast_toNat_eq_self.mpr hf] using
      ENat.toNat_le_toNat (one_le_uniformMax (r := r) (j := k % m) hr) hf
  calc
    (uniformMax r m).toNat ^ (k / m)
      ≤ (uniformMax r (k / m * m)).toNat := uniformMax_toNat_pow_le_mul hr ht (k / m)
    _ = (uniformMax r (k / m * m)).toNat * 1 := (Nat.mul_one _).symm
    _ ≤ (uniformMax r (k / m * m)).toNat * (uniformMax r (k % m)).toNat :=
      Nat.mul_le_mul_left _ h1rem
    _ ≤ (uniformMax r (k / m * m + k % m)).toNat :=
      uniformMax_toNat_supermultiplicative hr ht
    _ = (uniformMax r k).toNat := by rw [hdiv]

/-- Fekete's lemma for the uniform sunflower extremal roots: when `optimalRate r ≠ ⊤`,
`M_r(k)^{1/k} → optimalBase r` as `k → ∞`. -/
theorem tendsto_uniformRoots_optimalBase {r : ℕ} (hr : 2 ≤ r) (ht : optimalRate r ≠ ⊤) :
    Tendsto (fun k : ℕ => ((uniformMax r k).toNat : ℝ) ^ ((k : ℝ)⁻¹))
      atTop (𝓝 (optimalBase r)) := by
  have hr0 : r ≠ 0 := by omega
  have hbdd := bddAbove_uniformRoots_of_rate_ne_top hr0 ht
  have h1 : ∀ j : ℕ, (1 : ℝ) ≤ ((uniformMax r j).toNat : ℝ) := by
    intro j
    have hf := (uniformMax_finite_of_rate_ne_top (j := j) hr0 ht).ne_top
    have h1j : 1 ≤ (uniformMax r j).toNat := by
      simpa [ENat.natCast_toNat_eq_self.mpr hf] using
        ENat.toNat_le_toNat (one_le_uniformMax (r := r) (j := j) hr) hf
    exact_mod_cast h1j
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    by_cases ha1 : a < 1
    · filter_upwards [eventually_ge_atTop 1] with k _hk
      have hk1 : (1 : ℝ) ≤ ((uniformMax r k).toNat : ℝ) ^ ((k : ℝ)⁻¹) :=
        Real.one_le_rpow (h1 k) (by positivity)
      exact ha1.trans_le hk1
    · have ha1' : 1 ≤ a := not_lt.mp ha1
      have hapos : 0 < a := zero_lt_one.trans_le ha1'
      have hne : (uniformRoots r).Nonempty := ⟨_, ⟨1, one_ne_zero, rfl⟩⟩
      obtain ⟨_, ⟨m, hm0, rfl⟩, hma⟩ := (lt_csSup_iff hbdd hne).mp ha
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      let M := ((uniformMax r m).toNat : ℝ)
      let um := M ^ ((m : ℝ)⁻¹)
      change a < um at hma
      have hM1 : 1 ≤ M := h1 m
      have hMpos : 0 < M := zero_lt_one.trans_le hM1
      have hlog_lt : Real.log a < Real.log um := Real.log_lt_log hapos hma
      have hum_log : Real.log um = Real.log M / (m : ℝ) := by
        dsimp [um]
        rw [Real.log_rpow hMpos, mul_comm, ← div_eq_mul_inv]
      have hratio : Tendsto (fun k : ℕ => ((k / m : ℕ) : ℝ) * (m : ℝ) / (k : ℝ))
          atTop (𝓝 1) := by
        have hupper : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        have hlower : Tendsto (fun k : ℕ => 1 - (m : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
          have hdiv0 : Tendsto (fun k : ℕ => (m : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.sub hdiv0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with k hk
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hmod : (k / m) * m + k % m = k := by rw [mul_comm]; exact Nat.div_add_mod k m
          have hrem : k % m < m := Nat.mod_lt k hmpos
          have hineq : (k : ℝ) - m ≤ ((k / m : ℕ) : ℝ) * (m : ℝ) := by
            have hN : k ≤ (k / m) * m + m := by linarith
            have hR : (k : ℝ) ≤ ((k / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast hN
            linarith
          calc
            1 - (m : ℝ) / (k : ℝ) = ((k : ℝ) - m) / (k : ℝ) := by field_simp
            _ ≤ ((k / m : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) :=
              div_le_div_of_nonneg_right hineq hkpos.le
        · filter_upwards [eventually_ge_atTop 1] with k hk
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hleN : (k / m) * m ≤ k := Nat.div_mul_le_self k m
          have hleR : ((k / m : ℕ) : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hleN
          exact (div_le_one hkpos).mpr hleR
      have hscaled : Tendsto (fun k : ℕ => (((k / m : ℕ) : ℝ) * (m : ℝ) / (k : ℝ)) * Real.log um)
          atTop (𝓝 (Real.log um)) := by
        simpa using hratio.mul_const (Real.log um)
      filter_upwards [eventually_ge_atTop 1, hscaled.eventually (eventually_gt_nhds hlog_lt)]
        with k hk hkl
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hMkpos : 0 < ((uniformMax r k).toNat : ℝ) := zero_lt_one.trans_le (h1 k)
      have hpow : M ^ (k / m) ≤ ((uniformMax r k).toNat : ℝ) := by
        dsimp [M]
        exact_mod_cast uniformMax_toNat_pow_div_le hr ht hmpos
      have hlogpow : ((k / m : ℕ) : ℝ) * Real.log M ≤ Real.log ((uniformMax r k).toNat : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hMpos _) hpow
      have hlog_uk : Real.log (((uniformMax r k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) =
          Real.log ((uniformMax r k).toNat : ℝ) / (k : ℝ) := by
        rw [Real.log_rpow hMkpos, mul_comm, ← div_eq_mul_inv]
      have hcomb : Real.log a < Real.log (((uniformMax r k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) := by
        calc
          Real.log a < (((k / m : ℕ) : ℝ) * (m : ℝ) / (k : ℝ)) * Real.log um := hkl
          _ = (((k / m : ℕ) : ℝ) * Real.log M) / (k : ℝ) := by
            rw [hum_log]
            have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
            field_simp
          _ ≤ Real.log ((uniformMax r k).toNat : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right hlogpow hkpos.le
          _ = Real.log (((uniformMax r k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) := hlog_uk.symm
      exact (Real.log_lt_log_iff hapos (Real.rpow_pos_of_pos hMkpos _)).mp hcomb
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hle : ((uniformMax r k).toNat : ℝ) ^ ((k : ℝ)⁻¹) ≤ optimalBase r :=
      le_csSup hbdd ⟨k, Nat.pos_iff_ne_zero.mp hk, rfl⟩
    exact hle.trans_lt ha

#print axioms uniformMax_one
#print axioms sub_one_le_optimalBase
#print axioms card_le_uniformMax_of_card_le
#print axioms uniformMax_supermultiplicative
#print axioms tendsto_uniformRoots_optimalBase

end Erdos535Constants
