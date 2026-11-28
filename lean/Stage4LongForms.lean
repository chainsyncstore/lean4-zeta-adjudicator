import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 4: Simplified & Translated Pillar C (Integral Forms Are Long — Theorem C)

This file translates and simplifies the core quantitative engine of **Pillar C** of
`lsernau/grh-lean` (`grh-compact/src/New/Heights/Heights.lean`, `New/Rows/LiftVolumeHeight.lean`,
`New/Exchange/CrudeRows.lean`, `New/Selmer/FitTwistsExist.lean`, and
`New/Endgame/LongForms.lean`) into clean Lean 4.15.0 + Mathlib, discharging `thmC_long`
in Stage 2's `CovolumeSqueezeData`.

Zero `sorry`, zero custom axioms.
-/

namespace Stage4LongForms

open Real Finset Filter

/- ============================================================================
   SECTION 1: ABSTRACT HEIGHT ALGEBRA & PRODUCT FORMULA (`New/Heights/Heights.lean`)
   ============================================================================ -/

/-- Abstract place-indexed multiplicative valuation system capturing `New/Heights/Heights.lean`:
    `archNorm σ H` models `‖σ H‖` for `σ ∈ Aut ℂ`, `padicNorm ι x` models `‖ι.2 x‖` for
    `ι : PrimePadicIso` above prime `primeOf ι`, and `product_formula` is the logarithmic
    product formula `0 ≤ α + ∑_{p < M} e p` for any `H ≠ 0` bounded by `exp α` and `exp (e p)`. -/
structure HeightSystem (Arch ι : Type*) where
  primeOf : ι → ℕ
  archNorm : Arch → ℂ → ℝ
  padicNorm : ι → ℂ → ℝ
  archNorm_nonneg : ∀ σ z, 0 ≤ archNorm σ z
  padicNorm_nonneg : ∀ i z, 0 ≤ padicNorm i z
  archNorm_one : ∀ σ, archNorm σ 1 = 1
  padicNorm_one : ∀ i, padicNorm i 1 = 1
  archNorm_mul : ∀ σ z w, archNorm σ (z * w) = archNorm σ z * archNorm σ w
  padicNorm_mul : ∀ i z w, padicNorm i (z * w) = padicNorm i z * padicNorm i w
  product_formula :
    ∀ {H : ℂ} {α : ℝ} {e : ℕ → ℝ}, H ≠ 0 →
      (∀ σ, archNorm σ H ≤ Real.exp α) →
      (∀ i, padicNorm i H ≤ Real.exp (e (primeOf i))) →
      ∀ {c : ℝ}, (∀ᶠ M in atTop, α + ∑ l ∈ (Finset.range M).filter Nat.Prime, e l ≤ c) →
      0 ≤ c

/-- Exact translation of `HeightLe` from `New/Heights/Heights.lean:21-23`:
    a family `y : ι → ℂ` has height at most `c` if there exist `H ≠ 0`, `α : ℝ`, and `e : ℕ → ℝ`
    with `archNorm σ H ≤ exp α`, `padicNorm i (H * y i) ≤ exp (e (primeOf i))`, and
    `α + ∑_{l < M, l prime} e l ≤ c` for all sufficiently large `M`. -/
def HeightLe {Arch ι : Type*} (S : HeightSystem Arch ι) (c : ℝ) (y : ι → ℂ) : Prop :=
  ∃ (H : ℂ) (α : ℝ) (e : ℕ → ℝ),
    H ≠ 0 ∧
    (∀ σ, S.archNorm σ H ≤ Real.exp α) ∧
    (∀ i, S.padicNorm i (H * y i) ≤ Real.exp (e (S.primeOf i))) ∧
    ∀ᶠ M in atTop, α + ∑ l ∈ (Finset.range M).filter Nat.Prime, e l ≤ c

/-- Theorem S4-1 (`HeightLe.mono`, `Heights.lean:36-37`):
    Monotonicity in both the height bound `c ≤ c'` and local `p`-adic norms. -/
theorem stage4_heightLe_mono {Arch ι : Type*} {S : HeightSystem Arch ι}
    {c c' : ℝ} {y y' : ι → ℂ}
    (h : HeightLe S c y) (hc : c ≤ c') (hy : ∀ i, S.padicNorm i (y' i) ≤ S.padicNorm i (y i)) :
    HeightLe S c' y' := by
  rcases h with ⟨H, α, e, hH, harch, hpadic, hsum⟩
  refine ⟨H, α, e, hH, harch, ?_, ?_⟩
  · intro i
    have hmul : S.padicNorm i (H * y' i) ≤ S.padicNorm i (H * y i) := by
      rw [S.padicNorm_mul, S.padicNorm_mul]
      exact mul_le_mul_of_nonneg_left (hy i) (S.padicNorm_nonneg i H)
    exact le_trans hmul (hpadic i)
  · exact hsum.mono (fun M hM => le_trans hM hc)

/-- Lemma S4-1b (Trivial height `0` for the constant family `1`):
    `HeightLe S 0 (fun _ => 1)`. -/
theorem stage4_heightLe_one {Arch ι : Type*} (S : HeightSystem Arch ι) :
    HeightLe S 0 (fun _ => 1) := by
  refine ⟨1, 0, fun _ => 0, one_ne_zero, ?_, ?_, ?_⟩
  · intro σ; rw [S.archNorm_one, Real.exp_zero]
  · intro i; rw [mul_one, S.padicNorm_one, Real.exp_zero]
  · exact Eventually.of_forall (fun M => by simp)

/-- Theorem S4-2 (`HeightLe.mul`, `Heights.lean:47-50`):
    Subadditivity of heights under pointwise multiplication of families. -/
theorem stage4_heightLe_mul {Arch ι : Type*} {S : HeightSystem Arch ι}
    {c c' : ℝ} {y y' : ι → ℂ}
    (h : HeightLe S c y) (h' : HeightLe S c' y') :
    HeightLe S (c + c') (fun i => y i * y' i) := by
  rcases h with ⟨H, α, e, hH, harch, hpadic, hsum⟩
  rcases h' with ⟨K, β, f, hK, harch', hpadic', hsum'⟩
  refine ⟨H * K, α + β, fun l => e l + f l, mul_ne_zero hH hK, ?_, ?_, ?_⟩
  · intro σ
    rw [S.archNorm_mul, Real.exp_add]
    exact mul_le_mul (harch σ) (harch' σ) (S.archNorm_nonneg σ K) (Real.exp_nonneg α)
  · intro i
    have heq : H * K * (y i * y' i) = (H * y i) * (K * y' i) := by ring
    rw [heq, S.padicNorm_mul, Real.exp_add]
    exact mul_le_mul (hpadic i) (hpadic' i)
      (S.padicNorm_nonneg i (K * y' i)) (Real.exp_nonneg (e (S.primeOf i)))
  · filter_upwards [hsum, hsum'] with M hM hM'
    rw [Finset.sum_add_distrib]
    linarith

/-- Theorem S4-3 (`HeightLe.prod`, `Heights.lean:54-55`):
    Height bounds add over arbitrary finite products of families. -/
theorem stage4_heightLe_prod {Arch ι κ : Type*} [DecidableEq κ]
    {S : HeightSystem Arch ι} (s : Finset κ) (c : κ → ℝ) (y : κ → ι → ℂ)
    (h : ∀ j ∈ s, HeightLe S (c j) (y j)) :
    HeightLe S (∑ j ∈ s, c j) (fun i => ∏ j ∈ s, y j i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using stage4_heightLe_one S
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have ha_h : HeightLe S (c a) (y a) := h a (Finset.mem_insert_self a t)
    have ht_h : HeightLe S (∑ j ∈ t, c j) (fun i => ∏ j ∈ t, y j i) :=
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hmul := stage4_heightLe_mul ha_h ht_h
    have heq : (fun i => y a i * ∏ j ∈ t, y j i) = (fun i => ∏ j ∈ insert a t, y j i) := by
      funext i
      rw [Finset.prod_insert ha]
    rwa [heq] at hmul

/-- Theorem S4-4 (`HeightLe.pow`, `Heights.lean:59-60`):
    Raising a family to the `n`-th power scales its height bound by `n`. -/
theorem stage4_heightLe_pow {Arch ι : Type*} {S : HeightSystem Arch ι}
    {c : ℝ} {y : ι → ℂ} (h : HeightLe S c y) (n : ℕ) :
    HeightLe S ((n : ℝ) * c) (fun i => (y i) ^ n) := by
  induction n with
  | zero =>
    simpa using stage4_heightLe_one S
  | succ k ih =>
    have hmul := stage4_heightLe_mul ih h
    have hbound : (k : ℝ) * c + c = ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring
    have hfun : (fun i => y i ^ k * y i) = (fun i => y i ^ (k + 1)) := by
      funext i; rw [pow_succ]
    rwa [hbound, hfun] at hmul

/-- Theorem S4-5 (`HeightLe.nonneg`, `Heights.lean:65-77`):
    Product formula: any height bound `c` for the constant family `1` satisfies `0 ≤ c`. -/
theorem stage4_heightLe_nonneg {Arch ι : Type*} {S : HeightSystem Arch ι}
    {c : ℝ} (h : HeightLe S c (fun _ => 1)) : 0 ≤ c := by
  rcases h with ⟨H, α, e, hH, harch, hpadic, hsum⟩
  have hpadic' : ∀ i, S.padicNorm i H ≤ Real.exp (e (S.primeOf i)) := by
    intro i
    simpa [mul_one] using hpadic i
  exact S.product_formula hH harch hpadic' hsum

/- ============================================================================
   SECTION 2: LIFT-VOLUME RATIO FACTORIZATION (`heightLe_volume_ratio_sq`)
   Translated from `New/Endgame/LongForms.lean` (L19-32)
   ============================================================================ -/

/-- Theorem S4-6 (`Data.heightLe_volume_ratio_sq`, `LongForms.lean:19-32`):
    Given the volume factorization `z(θ) = c_ratio(θ)^d * ∏_{j=1}^m λ_j(θ)` (so
    `z(1)^2 / z(θ)^2 = (∏_{j=1}^m (λ_j(1) / λ_j(θ)))^2 * ((c_ratio(θ) / c_ratio(1))^2)⁻¹ ^ d`),
    where each of the `m` lifts has height `≤ d * k * (logB * B₀ - dirCost)` and the constant
    ratio has height `≤ 2 * (logB * budget)`, the squared volume ratio has height at most
    `2 * d * (2 * (logB * budget) - mainHeight)`. -/
theorem stage4_heightLe_volume_ratio_sq {Arch ι : Type*} {S : HeightSystem Arch ι}
    (m d : ℕ) {k logB B₀ dirCost budget mainHeight : ℝ}
    (hbudget : (m : ℝ) * k * B₀ = budget)
    (hmain : (m : ℝ) * k * dirCost = mainHeight)
    (liftRatio : ℕ → ι → ℂ) (constInvSq : ι → ℂ) (z1 : ℂ) (zθ : ι → ℂ)
    (hlift : ∀ j ∈ Finset.Icc 1 m,
      HeightLe S ((d : ℝ) * (k * (logB * B₀ - dirCost))) (liftRatio j))
    (hconst : HeightLe S (2 * (logB * budget)) constInvSq)
    (hvol : ∀ i, z1 ^ 2 / (zθ i) ^ 2 =
      (∏ j ∈ Finset.Icc 1 m, liftRatio j i) ^ 2 * (constInvSq i) ^ d) :
    HeightLe S (2 * (d : ℝ) * (2 * (logB * budget) - mainHeight))
      (fun i => z1 ^ 2 / (zθ i) ^ 2) := by
  have hprod := stage4_heightLe_prod (Finset.Icc 1 m)
    (fun _ => (d : ℝ) * (k * (logB * B₀ - dirCost))) liftRatio hlift
  have hprod_sum :
      (∑ _j ∈ Finset.Icc 1 m, (d : ℝ) * (k * (logB * B₀ - dirCost))) =
        (d : ℝ) * (logB * budget - mainHeight) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc
      (m : ℝ) * ((d : ℝ) * (k * (logB * B₀ - dirCost)))
          = (d : ℝ) * (logB * ((m : ℝ) * k * B₀) - ((m : ℝ) * k * dirCost)) := by ring
      _ = (d : ℝ) * (logB * budget - mainHeight) := by rw [hbudget, hmain]
  rw [hprod_sum] at hprod
  have hlifts_sq := stage4_heightLe_pow hprod 2
  have hconst_pow := stage4_heightLe_pow hconst d
  have hcomb := stage4_heightLe_mul hlifts_sq hconst_pow
  have hbound_eq :
      ((2 : ℕ) : ℝ) * ((d : ℝ) * (logB * budget - mainHeight)) +
        (d : ℝ) * (2 * (logB * budget)) =
      2 * (d : ℝ) * (2 * (logB * budget) - mainHeight) := by
    push_cast; ring
  rw [hbound_eq] at hcomb
  refine stage4_heightLe_mono hcomb le_rfl ?_
  intro i
  rw [hvol i]

/- ============================================================================
   SECTION 3: CRUDE-ROW BASIS COMPLETION & FULL THEOREM C DISCHARGE
   Translated from `New/Endgame/LongForms.lean` (L39-71)
   ============================================================================ -/

/-- Theorem S4-7 (Crude-Row Basis Completion Penalty, `LongForms.lean:54-55`):
    Completing `n ≥ (1 - 4 / b²) * d` independent rows to a basis with `k_crude = d - n`
    crude rows whose combined conjugate + scalar height per row is `≤ b³ / 4` adds at most
    `d * b` to the height bound `V + 2 * δ`. -/
theorem stage4_crude_rows_completion_bound {d n b V δ rowCost : ℝ}
    (hd : 0 ≤ d) (hb : 0 < b)
    (hn_le : n ≤ d)
    (hspan : (1 - 4 / b ^ 2) * d ≤ n)
    (hcost_nonneg : 0 ≤ rowCost)
    (hcost_le : rowCost ≤ b ^ 3 / 4) :
    V + 2 * δ + (d - n) * rowCost ≤ V + 2 * δ + d * b := by
  have hdn_nonneg : 0 ≤ d - n := sub_nonneg.mpr hn_le
  have hdn_le : d - n ≤ (4 / b ^ 2) * d := by linarith
  have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hb)
  have h1 : (d - n) * rowCost ≤ (4 / b ^ 2) * d * rowCost :=
    mul_le_mul_of_nonneg_right hdn_le hcost_nonneg
  have h2 : (4 / b ^ 2) * d * rowCost ≤ (4 / b ^ 2) * d * (b ^ 3 / 4) :=
    mul_le_mul_of_nonneg_left hcost_le (by positivity)
  have h3 : (4 / b ^ 2) * d * (b ^ 3 / 4) = d * b := by
    field_simp [hb2_ne]
    ring
  linarith

/-- Theorem S4-8 (`Data.integral_forms_long` — Full Theorem C Discharge, `LongForms.lean:63-71`):
    Combines the twisted-over-untwisted row height bound `HeightLe (V + 2δ + d*b) (zθ / z1)`
    with `stage4_heightLe_volume_ratio_sq` (`HeightLe (2d(2L - h_main)) (z1² / zθ²)`) via the
    product formula `stage4_heightLe_nonneg` on `(zθ / z1)² * (z1² / zθ²) = 1`, discharging
    `d * (mainHeight - 3 * (logB * budget)) ≤ V + 2 * δ` (`thmC_long` of Stage 2). -/
theorem stage4_integral_forms_long {Arch ι : Type*} {S : HeightSystem Arch ι}
    (d : ℕ) {mainHeight logB budget V δ b : ℝ}
    (z1 : ℂ) (zθ : ι → ℂ)
    (hz1 : z1 ≠ 0) (hzθ : ∀ i, zθ i ≠ 0)
    (hrows : HeightLe S (V + 2 * δ + (d : ℝ) * b) (fun i => zθ i / z1))
    (hratio : HeightLe S (2 * (d : ℝ) * (2 * (logB * budget) - mainHeight))
      (fun i => z1 ^ 2 / (zθ i) ^ 2))
    (hbL : b ≤ logB * budget) :
    (d : ℝ) * (mainHeight - 3 * (logB * budget)) ≤ V + 2 * δ := by
  have hsq := stage4_heightLe_pow hrows 2
  have hprod := stage4_heightLe_mul hsq hratio
  have hone : HeightLe S
      (((2 : ℕ) : ℝ) * (V + 2 * δ + (d : ℝ) * b) +
        2 * (d : ℝ) * (2 * (logB * budget) - mainHeight)) (fun _ => 1) := by
    refine stage4_heightLe_mono hprod le_rfl ?_
    intro i
    have hcancel : (zθ i / z1) ^ 2 * (z1 ^ 2 / (zθ i) ^ 2) = 1 := by
      field_simp [hz1, hzθ i]
    rw [hcancel]
  have hnonneg := stage4_heightLe_nonneg hone
  have hdb : (d : ℝ) * b ≤ (d : ℝ) * (logB * budget) :=
    mul_le_mul_of_nonneg_left hbL (Nat.cast_nonneg d)
  push_cast at hnonneg
  linarith

end Stage4LongForms
