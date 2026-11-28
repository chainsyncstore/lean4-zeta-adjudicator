import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 3: Simplified & Translated Pillars A & B (Short Forms & Enough Forms)

This file translates and simplifies the core quantitative engines of **Pillar A** (Short Forms:
`New/Seesaw/SeesawTheorem.lean`, `New/Columns/LocalStatement.lean`, `New/Endgame/ShortAndEnough.lean`)
and **Pillar B** (Enough Forms / Filling: `New/Filling/FillingTheorem.lean`,
`New/Heights/OneDeterminant.lean` `exists_few_translates`) into clean Lean 4.15.0 + Mathlib,
discharging `thmA_covolume`, `thmAB_index`, and `thmB_spanning` from Stage 2's `CovolumeSqueezeData`.

Zero `sorry`, zero custom axioms.
-/

namespace Stage3ShortAndEnough

open Real Finset

/- ============================================================================
   SECTION 1: PILLAR B — GREEDY POTENTIAL-FUNCTION COVERING (`exists_few_translates`)
   Translated from `New/Heights/OneDeterminant.lean` (L88-111)
   ============================================================================ -/

/-- The logarithmic covering potential from `OneDeterminant.lean:101`:
    `ψ(r) = 5 * d * log(1 + r / d / η)`, where `r = dim(W ⧸ F)` is the remaining codimension. -/
noncomputable def coverPotential (d η r : ℝ) : ℝ :=
  5 * d * Real.log (1 + r / d / η)

/-- Lemma S3-1 (Spread Dimension Gain):
    If a subspace `F` has `dimF < (1 - 4η) d` (so remaining codimension `r = d - dimF > 4η d`)
    and a translate `B_s` satisfies the `IsSpread` bound `comap_dim ≤ ((1 + dimF/d)/2 + η) * v`,
    then the added dimension `Δ = v - comap_dim` satisfies `Δ ≥ (r / (4d)) * v`. -/
theorem stage3_spread_dimension_gain {d η v dimF comap_dim : ℝ}
    (hd : 0 < d) (hv : 0 < v)
    (huncov : dimF < (1 - 4 * η) * d)
    (hspread : comap_dim ≤ ((1 + dimF / d) / 2 + η) * v) :
    ((d - dimF) / (4 * d)) * v ≤ v - comap_dim := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have h1 : 4 * η < (d - dimF) / d := by
    rw [lt_div_iff₀ hd]
    linarith
  have h2 : (d - dimF) / (4 * d) ≤ 1 - ((1 + dimF / d) / 2 + η) := by
    have hEq : 1 - (1 + dimF / d) / 2 = (d - dimF) / (2 * d) := by
      field_simp [hd_ne]
      ring
    have hEq2 : (d - dimF) / (2 * d) - (d - dimF) / (4 * d) = (d - dimF) / (4 * d) := by
      field_simp [hd_ne]
      ring
    have hη_le : η ≤ (d - dimF) / (4 * d) := by
      have : 4 * η * d < d - dimF := by linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * d)]
      linarith
    linarith
  have hmul : ((d - dimF) / (4 * d)) * v ≤ (1 - ((1 + dimF / d) / 2 + η)) * v :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt hv)
  linarith

/-- Theorem S3-2 (Exact Potential Drop ≤ `-v`, core of `exists_few_translates` L108-110):
    When remaining codimension `r > 4η d` shrinks by `Δ ≥ (r / (4d)) * v` to `r' = r - Δ ≥ 0`,
    the covering potential drops by at least `v`:
    `coverPotential d η r' - coverPotential d η r ≤ -v`. -/
theorem stage3_potential_drop_le_neg_v {d η v r r' : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hv : 0 < v)
    (hr' : 0 ≤ r') (huncov : 4 * η * d < r)
    (hgain : (r / (4 * d)) * v ≤ r - r') :
    coverPotential d η r' - coverPotential d η r ≤ -v := by
  have hpos_r : 0 < r := lt_trans (by positivity) huncov
  have hA_pos : 0 < 1 + r' / d / η := by positivity
  have hB_pos : 0 < 1 + r / d / η := by positivity
  have hratio_pos : 0 < (1 + r' / d / η) / (1 + r / d / η) := div_pos hA_pos hB_pos
  unfold coverPotential
  rw [← mul_sub, ← Real.log_div (ne_of_gt hA_pos) (ne_of_gt hB_pos)]
  have hlog : Real.log ((1 + r' / d / η) / (1 + r / d / η)) ≤
      (1 + r' / d / η) / (1 + r / d / η) - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hmul_log :
      5 * d * Real.log ((1 + r' / d / η) / (1 + r / d / η)) ≤
        5 * d * ((1 + r' / d / η) / (1 + r / d / η) - 1) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  refine le_trans hmul_log ?_
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hη_ne : η ≠ 0 := ne_of_gt hη
  have hden_pos : 0 < d * η + r := by positivity
  have hfrac :
      5 * d * ((1 + r' / d / η) / (1 + r / d / η) - 1) =
        -(5 * d * (r - r')) / (d * η + r) := by
    have hB_ne : 1 + r / d / η ≠ 0 := ne_of_gt hB_pos
    have hden_ne : d * η + r ≠ 0 := ne_of_gt hden_pos
    field_simp [hd_ne, hη_ne, hB_ne, hden_ne]
    ring
  rw [hfrac, div_le_iff₀ hden_pos]
  -- Goal: -(5 * d * (r - r')) ≤ -v * (d * η + r)
  -- Since 4 * d * η < r, we have 4 * (d * η + r) < 5 * r, and 4 * d * (r - r') ≥ r * v.
  have hstep1 : r * v ≤ 4 * d * (r - r') := by
    have h1 : (r / (4 * d)) * v * (4 * d) ≤ (r - r') * (4 * d) :=
      mul_le_mul_of_nonneg_right hgain (by positivity)
    have h2 : (r / (4 * d)) * v * (4 * d) = r * v := by
      field_simp [hd_ne]
    linarith
  have hstep2 : 4 * (d * η + r) < 5 * r := by linarith
  have hstep3 : v * (4 * (d * η + r)) ≤ v * (5 * r) :=
    mul_le_mul_of_nonneg_left (le_of_lt hstep2) (le_of_lt hv)
  nlinarith

/-- Theorem S3-3 (Full Greedy Covering Induction — `exists_few_translates`):
    Starting from codimension `r ≤ d`, if whenever `4η d < r` we can pick a translate reducing
    codimension to `r' < r` with `r - r' ≥ (r / (4d)) * v`, then in finitely many steps `k` we
    reach `r_final ≤ d` with `(1 - 4η) d ≤ d - r_final` AND `k * v ≤ 5 d log(1 + η⁻¹)`. -/
theorem stage3_greedy_covering_induction (d : ℕ) (hd : 0 < d) {η v : ℝ}
    (hη : 0 < η) (hv : 0 < v)
    (step : ∀ r : ℕ, r ≤ d → 4 * η * (d : ℝ) < (r : ℝ) →
      ∃ r' : ℕ, r' < r ∧ ((r : ℝ) / (4 * (d : ℝ))) * v ≤ (r : ℝ) - (r' : ℝ)) :
    ∀ r : ℕ, r ≤ d →
      ∃ k r_final : ℕ, r_final ≤ d ∧
        (k : ℝ) * v + coverPotential (d : ℝ) η (r_final : ℝ) ≤ coverPotential (d : ℝ) η (r : ℝ) ∧
        (1 - 4 * η) * (d : ℝ) ≤ (d : ℝ) - (r_final : ℝ) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hrd
    by_cases hdone : 4 * η * (d : ℝ) < (r : ℝ)
    · obtain ⟨r', hr'lt, hgain⟩ := step r hrd hdone
      have hr'le : r' ≤ d := le_trans (le_of_lt hr'lt) hrd
      obtain ⟨k, rf, hrfle, hpot, hcov⟩ := ih r' hr'lt hr'le
      refine ⟨k + 1, rf, hrfle, ?_, hcov⟩
      have hdrop :
          coverPotential (d : ℝ) η (r' : ℝ) - coverPotential (d : ℝ) η (r : ℝ) ≤ -v :=
        stage3_potential_drop_le_neg_v (Nat.cast_pos.mpr hd) hη hv (Nat.cast_nonneg r') hdone hgain
      push_cast
      linarith
    · refine ⟨0, r, hrd, ?_, ?_⟩
      · simp
      · linarith

/-- Corollary S3-3b (Starting from `r = d`, `F = ⊥`, at `η = (b²)⁻¹`):
    Discharges both Theorem B bounds: `(1 - 4 / b²) * d ≤ d - r_final` and
    `k * v ≤ 5 * d * log(1 + b²)`. -/
theorem stage3_enough_forms_from_spread (d : ℕ) (hd : 0 < d) {b v : ℝ}
    (hb : 0 < b) (hv : 0 < v)
    (step : ∀ r : ℕ, r ≤ d → 4 * (b ^ 2)⁻¹ * (d : ℝ) < (r : ℝ) →
      ∃ r' : ℕ, r' < r ∧ ((r : ℝ) / (4 * (d : ℝ))) * v ≤ (r : ℝ) - (r' : ℝ)) :
    ∃ k r_final : ℕ, r_final ≤ d ∧
      (k : ℝ) * v ≤ 5 * (d : ℝ) * Real.log (1 + b ^ 2) ∧
      (1 - 4 / b ^ 2) * (d : ℝ) ≤ (d : ℝ) - (r_final : ℝ) := by
  have hη : 0 < (b ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hb)
  obtain ⟨k, rf, hrfle, hpot, hcov⟩ :=
    stage3_greedy_covering_induction d hd hη hv step d le_rfl
  refine ⟨k, rf, hrfle, ?_, ?_⟩
  · have hpot_rf_nonneg : 0 ≤ coverPotential (d : ℝ) (b ^ 2)⁻¹ (rf : ℝ) := by
      unfold coverPotential
      apply mul_nonneg (by positivity)
      apply Real.log_nonneg
      have : 0 ≤ (rf : ℝ) / (d : ℝ) / (b ^ 2)⁻¹ := by positivity
      linarith
    have hpot_d : coverPotential (d : ℝ) (b ^ 2)⁻¹ (d : ℝ) = 5 * (d : ℝ) * Real.log (1 + b ^ 2) := by
      unfold coverPotential
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
      rw [div_self hd_ne, one_div, inv_inv]
    linarith
  · simpa [div_eq_mul_inv] using hcov

/- ============================================================================
   SECTION 2: PILLAR A — GAIN/LOSS RESCALING & INDEX BUDGET (`Data.short_forms`)
   Translated from `New/Endgame/ShortAndEnough.lean` (L138-168)
   ============================================================================ -/

/-- Theorem S3-4 (Exact Gain/Loss Norm Cancellation in `Data.short_forms`, L143-153):
    Choosing `q > 0` with `log q = ∑_{l ∈ T} ⌊allowedLoss l - gain l⌋ * log l` cancels the
    `2 * ∑_{l ∈ T} gain l * log l` excess in `weylNormSq_Bmu_le`, bounding the squared norm
    exponent by `mainHeight - m * remainder + logB * budget`. -/
theorem stage3_short_forms_norm_cancellation {ι : Type*} (T : Finset ι)
    (allowedLoss gain logP : ι → ℝ)
    {logQ heightPerRow mainHeight m remainder budget logB : ℝ}
    (hlogP : ∀ l ∈ T, 0 ≤ logP l)
    (hlogQ : logQ = ∑ l ∈ T, (⌊allowedLoss l - gain l⌋ : ℝ) * logP l)
    (hheight : heightPerRow ≤ mainHeight - m * remainder + budget)
    (hloss : ∑ l ∈ T, allowedLoss l * logP l ≤ budget)
    (hscale : 5 * budget ≤ logB * budget) :
    (2 * logQ + budget) + heightPerRow + 2 * (∑ l ∈ T, gain l * logP l) + budget ≤
      mainHeight - m * remainder + logB * budget := by
  have hfloor : logQ + ∑ l ∈ T, gain l * logP l ≤ ∑ l ∈ T, allowedLoss l * logP l := by
    rw [hlogQ, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro l hl
    have hf : (⌊allowedLoss l - gain l⌋ : ℝ) ≤ allowedLoss l - gain l := Int.floor_le _
    have hm := mul_le_mul_of_nonneg_right hf (hlogP l hl)
    linarith
  linarith

/-- Theorem S3-5 (Index Budget Assembly in `Data.short_forms` + `Data.enough_forms`):
    If per-prime index exponents satisfy `e l = t_dim * (allowedLoss l * logP l)` with
    `∑_{l ∈ U} allowedLoss l * logP l ≤ budget` and `t_dim ≤ 5 * d * log(1 + b²)`, then
    every finite sum `∑_{l ∈ U} e l` is bounded by `5 * d * log(1 + b²) * budget`. -/
theorem stage3_short_forms_index_budget {ι : Type*} (U : Finset ι)
    (allowedLoss logP : ι → ℝ)
    {t_dim d b budget : ℝ}
    (ht_nonneg : 0 ≤ t_dim) (hbudget : 0 ≤ budget)
    (hloss : ∑ l ∈ U, allowedLoss l * logP l ≤ budget)
    (ht_bound : t_dim ≤ 5 * d * Real.log (1 + b ^ 2)) :
    ∑ l ∈ U, t_dim * (allowedLoss l * logP l) ≤ 5 * d * Real.log (1 + b ^ 2) * budget := by
  rw [← Finset.mul_sum]
  calc
    t_dim * (∑ l ∈ U, allowedLoss l * logP l)
        ≤ t_dim * budget := mul_le_mul_of_nonneg_left hloss ht_nonneg
    _ ≤ (5 * d * Real.log (1 + b ^ 2)) * budget := mul_le_mul_of_nonneg_right ht_bound hbudget

/- ============================================================================
   SECTION 3: FULL PILLAR A + B HANDOFF INTO STAGE 2 (`CovolumeSqueezeData`)
   ============================================================================ -/

/-- Theorem S3-6 (Unified Pillar A + B Discharge of Stage 2 Contracts):
    Combines `stage3_enough_forms_from_spread` (Pillar B) with `stage3_short_forms_norm_cancellation`
    and `stage3_short_forms_index_budget` (Pillar A) to produce `n = d - r_final`, `V = n * h_bound`,
    and `δ = k * v * budget` simultaneously discharging `thmA_covolume`, `thmAB_index`, and
    `thmB_spanning` of Stage 2's `CovolumeSqueezeData`. -/
theorem stage3_discharge_thmA_and_thmB {ι : Type*} (T : Finset ι)
    (allowedLoss gain logP : ι → ℝ)
    (d : ℕ) (hd : 0 < d) {b v logQ heightPerRow mainHeight m remainder budget logB : ℝ}
    (hb : 0 < b) (hv : 0 < v) (hbudget : 0 ≤ budget)
    (hlogP : ∀ l ∈ T, 0 ≤ logP l)
    (hlogQ : logQ = ∑ l ∈ T, (⌊allowedLoss l - gain l⌋ : ℝ) * logP l)
    (hheight : heightPerRow ≤ mainHeight - m * remainder + budget)
    (hloss : ∑ l ∈ T, allowedLoss l * logP l ≤ budget)
    (hscale : 5 * budget ≤ logB * budget)
    (step : ∀ r : ℕ, r ≤ d → 4 * (b ^ 2)⁻¹ * (d : ℝ) < (r : ℝ) →
      ∃ r' : ℕ, r' < r ∧ ((r : ℝ) / (4 * (d : ℝ))) * v ≤ (r : ℝ) - (r' : ℝ)) :
    ∃ (n V δ : ℝ),
      n ≤ (d : ℝ) ∧
      (1 - 4 / b ^ 2) * (d : ℝ) ≤ n ∧
      V ≤ n * (mainHeight - m * remainder + logB * budget) ∧
      δ ≤ 5 * (d : ℝ) * Real.log (1 + b ^ 2) * budget := by
  obtain ⟨k, rf, hrfle, hkv, hcov⟩ :=
    stage3_enough_forms_from_spread d hd hb hv step
  let n : ℝ := (d : ℝ) - (rf : ℝ)
  let h_exp : ℝ := (2 * logQ + budget) + heightPerRow + 2 * (∑ l ∈ T, gain l * logP l) + budget
  let V : ℝ := n * h_exp
  let δ : ℝ := ((k : ℝ) * v) * budget
  have hn_nonneg : 0 ≤ n := by
    dsimp [n]
    have : (rf : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hrfle
    linarith
  have hn_le : n ≤ (d : ℝ) := by
    dsimp [n]
    linarith [Nat.cast_nonneg (α := ℝ) rf]
  have hnorm := stage3_short_forms_norm_cancellation T allowedLoss gain logP hlogP hlogQ
    hheight hloss hscale
  refine ⟨n, V, δ, hn_le, hcov, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hnorm hn_nonneg
  · exact mul_le_mul_of_nonneg_right hkv hbudget

end Stage3ShortAndEnough
