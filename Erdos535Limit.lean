import Erdos535BlockProduct
import Erdos535ValuationLayers
import Mathlib.Topology.Instances.EReal.Lemmas

/-! The exact limiting growth of the equal-pairwise-gcd extremal function. -/

open Filter Finset Real Erdos535ValuationLayers
open scoped Topology ENat

namespace Erdos535Limit

private noncomputable def admissibleFamilies (r N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 N).powerset.filter (NoEqualPairwiseGcd r)

private theorem mem_admissibleFamilies {r N : ℕ} {A : Finset ℕ} :
    A ∈ admissibleFamilies r N ↔ A ⊆ Icc 1 N ∧ NoEqualPairwiseGcd r A := by
  classical
  simp [admissibleFamilies]

private theorem admissibleFamilies_nonempty {r N : ℕ} (hr : r ≠ 0) :
    (admissibleFamilies r N).Nonempty := by
  refine ⟨∅, mem_admissibleFamilies.mpr ⟨empty_subset _, ?_⟩⟩
  rintro ⟨G, hG, hrG, _⟩
  simp [subset_empty.mp hG] at hrG
  exact hr hrG.symm

/-- The greatest cardinality of a subset of $[1,N]$ avoiding the forbidden gcd configuration. -/
noncomputable def extremalGcd (r N : ℕ) : ℕ :=
  (admissibleFamilies r N).sup card

theorem card_le_extremalGcd {r N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hfree : NoEqualPairwiseGcd r A) :
    A.card ≤ extremalGcd r N :=
  le_sup (f := card) (mem_admissibleFamilies.mpr ⟨hA, hfree⟩)

theorem extremalGcd_attained {r N : ℕ} (hr : r ≠ 0) :
    ∃ A ⊆ Icc 1 N, NoEqualPairwiseGcd r A ∧ A.card = extremalGcd r N := by
  classical
  let cs := (admissibleFamilies r N).image card
  have hcs : cs.Nonempty := (admissibleFamilies_nonempty hr).image _
  obtain ⟨A, hA, hcard⟩ := mem_image.mp (max'_mem cs hcs)
  obtain ⟨hsub, hfree⟩ := mem_admissibleFamilies.mp hA
  refine ⟨A, hsub, hfree, le_antisymm (card_le_extremalGcd hsub hfree) ?_⟩
  apply Finset.sup_le
  intro B hB
  rw [hcard]
  exact le_max' cs B.card (mem_image_of_mem _ hB)

theorem extremalGcd_pos {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) : 0 < extremalGcd r N := by
  have hcard : ({1} : Finset ℕ).card ≤ extremalGcd r N := by
    apply card_le_extremalGcd (by simp [hN])
    rintro ⟨G, hG, hrG, _⟩
    have hs := card_le_card hG
    simp [hrG] at hs
    omega
  simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using hcard)

/-- The extended logarithm of the optimal exponential base for distinct uniform families.
Taking the supremum over witness families is equivalent to taking it over the rank maxima. -/
noncomputable def optimalRate (r : ℕ) : EReal :=
  sSup {x | ∃ (k : ℕ) (F : Finset (Finset (Σ _ : ℕ, ℕ))),
    0 < k ∧ (∀ S ∈ F, S.card = k) ∧ ¬Erdos535ValuationLayers.HasSunflower r F ∧
    x = ((log F.card / k : ℝ) : EReal)}

theorem rate_le_optimalRate {r k : ℕ} {F : Finset (Finset (Σ _ : ℕ, ℕ))}
    (hk : 0 < k) (hF : ∀ S ∈ F, S.card = k)
    (hfree : ¬Erdos535ValuationLayers.HasSunflower r F) :
    ((log F.card / k : ℝ) : EReal) ≤ optimalRate r :=
  le_sSup ⟨k, F, hk, hF, hfree, rfl⟩

theorem optimalRate_nonneg {r : ℕ} (hr : r ≠ 0) : 0 ≤ optimalRate r := by
  have hn : ¬Erdos535ValuationLayers.HasSunflower r (∅ : Finset (Finset (Σ _ : ℕ, ℕ))) := by
    rintro ⟨G, hG, hcard, _⟩
    simp only [subset_empty.mp hG, card_empty] at hcard
    exact hr hcard.symm
  simpa using (rate_le_optimalRate (k := 1) one_pos (by simp) hn)

private theorem uniform_card_le_exp {r j : ℕ} {F : Finset (Finset (Σ _ : ℕ, ℕ))}
    (hF : ∀ S ∈ F, S.card = j) (hf : ¬Erdos535ValuationLayers.HasSunflower r F) {b : ℝ}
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

private theorem uniformMax_finite_of_rate_le {r j : ℕ} {b : ℝ} (hb : optimalRate r ≤ (b : EReal)) :
    uniformMax r j < ⊤ := by
  apply lt_of_le_of_lt _ (ENat.natCast_lt_top ⌈exp b ^ j⌉₊)
  apply sSup_le
  rintro m ⟨F, hF, hf, rfl⟩
  have hc := (uniform_card_le_exp hF hf hb).trans (Nat.le_ceil _)
  have hc' : F.card ≤ ⌈exp b ^ j⌉₊ := by exact_mod_cast hc
  exact_mod_cast hc'

private theorem uniformMax_le_exp_of_rate_le {r j : ℕ} {b : ℝ}
    (hr : r ≠ 0) (hb : optimalRate r ≤ (b : EReal)) :
    ((uniformMax r j).toNat : ℝ) ≤ exp b ^ j := by
  obtain ⟨F, hF, hf, hcard⟩ := uniformMax_attained hr (uniformMax_finite_of_rate_le (j := j) hb)
  simpa [← hcard] using uniform_card_le_exp hF hf hb

/-- The normalized logarithm used by Erdős in equation (8). -/
noncomputable def normalizedGcd (r N : ℕ) : ℝ :=
  log (extremalGcd r N) * log (log N) / log N

private theorem eventually_normalizedGcd_lt {r : ℕ} (hr : 2 ≤ r)
    {b a : ℝ} (hb : optimalRate r ≤ (b : EReal)) (ha : b < a) :
    ∀ᶠ N : ℕ in atTop, normalizedGcd r N < a := by
  have hr' : r ≠ 0 := by omega
  have hb' : 0 ≤ b := EReal.coe_le_coe_iff.mp ((optimalRate_nonneg hr').trans hb)
  have hup := eventually_sharp_upper_bound (b := exp b)
    (one_le_exp_iff.mpr hb') (sub_pos.mpr ha) (fun _ => uniformMax_finite_of_rate_le hb)
    (fun _ => uniformMax_le_exp_of_rate_le hr' hb)
  filter_upwards [hup, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  obtain ⟨A, hA, hfree, hcard⟩ := extremalGcd_attained (N := N) hr'
  have hne : A.Nonempty := card_pos.mp (hcard ▸ extremalGcd_pos hr hN1)
  have h := hN A (fun n hn => mem_Icc.mp (hA hn)) hne hfree
  have ht : b + (a - b) = a := by ring
  simpa [normalizedGcd, hcard, log_exp, ht] using h

private theorem eventually_lt_normalizedGcd {r : ℕ} (hr : 2 ≤ r) {a : ℝ}
    (ha : (a : EReal) < optimalRate r) :
    ∀ᶠ N : ℕ in atTop, a < normalizedGcd r N := by
  obtain ⟨_, ⟨k, F, hk, hF, hf, rfl⟩, hlt⟩ := lt_sSup_iff.mp ha
  obtain ⟨m, H, hH, hHf, hcard⟩ := exists_finite_uniform_family_card hF hf
  have hd : a < log H.card / (k : ℝ) := by
    rw [hcard]
    exact EReal.coe_lt_coe_iff.mp hlt
  obtain ⟨θ, hθ, hθ1, haθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ a < θ * log H.card / k := by
    let d := log H.card / (k : ℝ)
    have hnonneg : 0 ≤ d := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
    have hd' : a < d := hd
    rcases eq_or_lt_of_le hnonneg with hzero | hpos
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      rw [mul_div_assoc, show log H.card / (k : ℝ) = 0 from hzero.symm, mul_zero]
      simpa only [← hzero] using hd'
    · obtain ⟨θ, hθ, hθ1⟩ := exists_between (max_lt zero_lt_one ((div_lt_iff₀ hpos).mpr (by simpa using hd')))
      refine ⟨θ, (le_max_left _ _).trans_lt hθ, hθ1, ?_⟩
      rw [mul_div_assoc, ← show d = log H.card / (k : ℝ) from rfl]
      exact (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hθ)
  have hL : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_normalized_log_card_gt hr hk hH (show ¬HasSunflower r H from hHf)
    hθ hθ1 haθ, hL.eventually_gt_atTop 1] with N hN hlog
  obtain ⟨A, hA, hltA, hAfree⟩ := hN
  have hAvoid : NoEqualPairwiseGcd r A := by
    rintro ⟨S, hS, hrS, d, hd⟩
    exact hAfree S hS hrS ⟨d, hd⟩
  have hcardle := card_le_extremalGcd hA hAvoid
  have h1 : 0 ≤ log (log (N : ℝ)) := log_nonneg hlog.le
  have h2 : 0 ≤ log (N : ℝ) := zero_le_one.trans hlog.le
  by_cases hzero : A.card = 0
  · rw [hzero, Nat.cast_zero, log_zero, zero_mul, zero_div] at hltA
    exact hltA.trans_le (div_nonneg (mul_nonneg (log_natCast_nonneg _) h1) h2)
  · have hpos : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hlogcard := log_le_log hpos (show (A.card : ℝ) ≤ extremalGcd r N by exact_mod_cast hcardle)
    exact hltA.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlogcard h1) h2)

/-- Equation (8) with the extended logarithm of the optimal sunflower base.
The theorem includes the case where the optimal base is infinite. -/
theorem tendsto_normalizedGcd_optimalRate {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun N : ℕ => (normalizedGcd r N : EReal)) atTop (𝓝 (optimalRate r)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    induction a using EReal.rec
    · exact Eventually.of_forall fun N => EReal.bot_lt_coe _
    · exact (eventually_lt_normalizedGcd hr ha).mono fun _ h => EReal.coe_lt_coe_iff.mpr h
    · exact (not_top_lt ha).elim
  · intro a ha
    induction a using EReal.rec
    · exact (not_lt_bot ha).elim
    · have hbot : optimalRate r ≠ ⊥ :=
        ((EReal.bot_lt_zero).trans_le (optimalRate_nonneg (by omega))).ne'
      have htop : optimalRate r ≠ ⊤ := (ha.trans (EReal.coe_lt_top _)).ne
      have he := EReal.coe_toReal htop hbot
      have hb : (optimalRate r).toReal < _ := EReal.coe_lt_coe_iff.mp (he.symm ▸ ha)
      exact (eventually_normalizedGcd_lt hr he.ge hb).mono fun _ h => EReal.coe_lt_coe_iff.mpr h
    · exact Eventually.of_forall fun N => EReal.coe_lt_top _

private theorem one_le_uniformMax {r j : ℕ} (hr : 2 ≤ r) : 1 ≤ uniformMax r j := by
  let u : ℕ ↪ (Σ _ : ℕ, ℕ) :=
    ⟨fun x => ⟨x, 0⟩, fun _ _ h => congrArg Sigma.fst h⟩
  let S := (range j).map u
  have hs : S.card = j := by simp [S]
  have hf : ¬Erdos535ValuationLayers.HasSunflower r {S} := by
    rintro ⟨G, hg, hcard, _⟩
    have h := card_le_card hg
    simp only [hcard, card_singleton] at h
    omega
  have hb := card_le_uniformMax (fun A hA => (mem_singleton.mp hA).symm ▸ hs) hf
  simpa using hb

/-- At a finite extended rate, the manuscript's real sunflower base is its exponential. -/
theorem optimalBase_eq_exp_optimalRate {r : ℕ} (hr : 2 ≤ r) (ht : optimalRate r ≠ ⊤) :
    optimalBase r = exp (optimalRate r).toReal := by
  have hr' : r ≠ 0 := by omega
  have hbot := (EReal.bot_lt_zero.trans_le (optimalRate_nonneg hr')).ne'
  let b := (optimalRate r).toReal
  have hb : (b : EReal) = optimalRate r := EReal.coe_toReal ht hbot
  have hfinite j := uniformMax_finite_of_rate_le (j := j) hb.ge
  have hMone (j : ℕ) : (1 : ℝ) ≤ (uniformMax r j).toNat := by
    have h := ENat.toNat_le_toNat (one_le_uniformMax (j := j) hr) (hfinite j).ne
    exact_mod_cast h
  have hupper : ∀ x ∈ uniformRoots r, x ≤ exp b := by
    rintro x ⟨j, hj, rfl⟩
    let M := ((uniformMax r j).toNat : ℝ)
    have hMpos : 0 < M := zero_lt_one.trans_le (hMone j)
    have hj' : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hp : M ≤ exp b ^ j := uniformMax_le_exp_of_rate_le hr' hb.ge
    have hlog := log_le_log hMpos hp
    rw [log_pow, log_exp] at hlog
    rw [rpow_def_of_pos hMpos, ← div_eq_mul_inv]
    exact exp_monotone ((div_le_iff₀ hj').mpr (by simpa [mul_comm] using hlog))
  have hbdd : BddAbove (uniformRoots r) := ⟨exp b, hupper⟩
  have hmem : ((uniformMax r 1).toNat : ℝ) ∈ uniformRoots r := by
    refine ⟨1, one_ne_zero, ?_⟩
    simp
  have hbase : 1 ≤ optimalBase r := (hMone 1).trans (le_csSup hbdd hmem)
  refine le_antisymm (csSup_le ⟨_, hmem⟩ hupper) ?_
  have hRate : optimalRate r ≤ (log (optimalBase r) : EReal) := by
    apply sSup_le
    rintro x ⟨j, F, hj, hF, hf, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    let M := ((uniformMax r j).toNat : ℝ)
    have hMpos : 0 < M := zero_lt_one.trans_le (hMone j)
    have hm : (F.card : ℝ) ≤ M := by
      have hh := ENat.toNat_le_toNat (card_le_uniformMax hF hf) (hfinite j).ne
      rw [ENat.toNat_natCast] at hh
      change (F.card : ℝ) ≤ ((uniformMax r j).toNat : ℝ)
      exact_mod_cast hh
    have hrank : M ^ ((j : ℝ)⁻¹) ≤ optimalBase r :=
      le_csSup hbdd ⟨j, hj.ne', rfl⟩
    have hranklog := log_le_log (rpow_pos_of_pos hMpos _) hrank
    rw [log_rpow hMpos, mul_comm, ← div_eq_mul_inv] at hranklog
    by_cases hcard : F.card = 0
    · simpa [hcard] using log_nonneg hbase
    · have hfpos : 0 < (F.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
      exact (div_le_div_of_nonneg_right (log_le_log hfpos hm) (Nat.cast_nonneg _)).trans hranklog
  have he : b ≤ log (optimalBase r) := EReal.coe_le_coe_iff.mp (hb ▸ hRate)
  exact (le_log_iff_exp_le (zero_lt_one.trans_le hbase)).mp he

/-- The qualitative fixed-petal bound implies finiteness of the extended optimal rate.
The input has the conclusion of the fixed-petal theorem specialized to this carrier. -/
theorem optimalRate_ne_top_of_fixedPetalBound {r : ℕ} {C : ℕ} (hC : 1 ≤ C)
    (hflower : ∀ (k : ℕ) (F : Finset (Finset (Σ _ : ℕ, ℕ))),
      (∀ S ∈ F, S.card = k) → C ^ k < F.card → Erdos535ValuationLayers.HasSunflower r F) :
    optimalRate r ≠ ⊤ := by
  have hc : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC
  have hRate : optimalRate r ≤ (log (C : ℝ) : EReal) := by
    apply sSup_le
    rintro x ⟨k, F, hk, hF, hf, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    by_cases hcard : F.card = 0
    · have hc1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
      simpa [hcard] using log_nonneg hc1
    · have hfpos : 0 < (F.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
      have hle : F.card ≤ C ^ k := le_of_not_gt fun h => hf (hflower k F hF h)
      have hlog := log_le_log hfpos (show (F.card : ℝ) ≤ (C : ℝ)^k by exact_mod_cast hle)
      rw [log_pow] at hlog
      exact (div_le_iff₀ hk').mpr (by simpa [mul_comm] using hlog)
  exact (hRate.trans_lt (EReal.coe_lt_top _)).ne

/-- The real-valued formulation of (8) once a finite sunflower bound is supplied. -/
theorem tendsto_normalizedGcd_log_optimalBase {r : ℕ} (hr : 2 ≤ r)
    (ht : optimalRate r ≠ ⊤) :
    Tendsto (normalizedGcd r) atTop (𝓝 (log (optimalBase r))) := by
  have hbot := (EReal.bot_lt_zero.trans_le (optimalRate_nonneg (by omega : r ≠ 0))).ne'
  apply EReal.tendsto_coe.mp
  rw [optimalBase_eq_exp_optimalRate hr ht, log_exp, EReal.coe_toReal ht hbot]
  exact tendsto_normalizedGcd_optimalRate hr

/-- Replacing the maximum size by Erdős's forcing threshold adds a vanishing term. -/
theorem tendsto_normalizedThreshold_optimalRate {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun N : ℕ => ((log ((extremalGcd r N : ℝ) + 1) *
      log (log N) / log N : ℝ) : EReal)) atTop (𝓝 (optimalRate r)) := by
  let L (N : ℕ) := log (N : ℝ)
  let q (N : ℕ) := log (L N) / L N
  let diff (N : ℕ) := (log ((extremalGcd r N : ℝ) + 1) - log (extremalGcd r N)) * q N
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 0) := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hdiff : Tendsto diff atTop (𝓝 0) := by
    have h2 : Tendsto (fun N => log 2 * q N) atTop (𝓝 0) := by simpa using hq.const_mul (log 2)
    have hBoth : ∀ᶠ N : ℕ in atTop, 0 ≤ diff N ∧ diff N ≤ log 2 * q N := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hL.eventually_gt_atTop 1] with N hN hLN
      let F : ℝ := extremalGcd r N
      have hF : 1 ≤ F := by
        change 1 ≤ (extremalGcd r N : ℝ)
        exact_mod_cast (extremalGcd_pos hr hN : 1 ≤ extremalGcd r N)
      have hFp : 0 < F := zero_lt_one.trans_le hF
      have hq' : 0 ≤ q N := div_nonneg (log_nonneg hLN.le) (zero_le_one.trans hLN.le)
      have hle : log (F + 1) ≤ log (2 * F) := log_le_log (by positivity) (by linarith)
      rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hFp.ne'] at hle
      exact ⟨mul_nonneg (sub_nonneg.mpr (log_le_log hFp (by linarith))) hq',
        mul_le_mul_of_nonneg_right (by linarith) hq'⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (hBoth.mono fun _ h => h.1) (hBoth.mono fun _ h => h.2)
  have hprod := (tendsto_normalizedGcd_optimalRate hr).prodMk_nhds (EReal.tendsto_coe.mpr hdiff)
  have hc : ContinuousAt (fun p : EReal × EReal => p.1 + p.2)
      (optimalRate r, ((0 : ℝ) : EReal)) :=
    EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))
  have h := hc.tendsto.comp hprod
  change Tendsto (fun N : ℕ => (normalizedGcd r N : EReal) + (diff N : EReal))
    atTop (𝓝 (optimalRate r + ((0 : ℝ) : EReal))) at h
  rw [EReal.coe_zero, add_zero] at h
  apply h.congr
  intro N
  rw [← EReal.coe_add]
  congr 1
  dsimp [normalizedGcd, diff, q, L]
  ring

/-- The original forcing-threshold formulation in real numbers. -/
theorem tendsto_normalizedThreshold_log_optimalBase {r : ℕ} (hr : 2 ≤ r)
    (ht : optimalRate r ≠ ⊤) :
    Tendsto (fun N : ℕ => log ((extremalGcd r N : ℝ) + 1) * log (log N) / log N)
      atTop (𝓝 (log (optimalBase r))) := by
  have hbot := (EReal.bot_lt_zero.trans_le (optimalRate_nonneg (by omega : r ≠ 0))).ne'
  apply EReal.tendsto_coe.mp
  rw [optimalBase_eq_exp_optimalRate hr ht, log_exp, EReal.coe_toReal ht hbot]
  exact tendsto_normalizedThreshold_optimalRate hr

#print axioms extremalGcd_attained
#print axioms tendsto_normalizedGcd_optimalRate
#print axioms optimalBase_eq_exp_optimalRate
#print axioms optimalRate_ne_top_of_fixedPetalBound
#print axioms tendsto_normalizedGcd_log_optimalBase
#print axioms tendsto_normalizedThreshold_optimalRate
#print axioms tendsto_normalizedThreshold_log_optimalBase

end Erdos535Limit
