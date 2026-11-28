import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Stage 12: Row Volume Factorisation and Crude-Row Route Cost (Boxes #7 & #8, remaining)

This file extracts and simplifies the algebraic and counting core of
`grh-compact/src/New/Rows/RowVolume.lean` (`normDet_sq_eq_pow_mul_det`,
`Data.volume_iota_eq_prod_liftVolume`) and of
`grh-compact/src/New/Exchange/CrudeRows.lean` (`Data.hasRoute_succ`, `Data.gridPeriod_climb`,
`Data.exists_mul_endPeriod_mem_embValRing`).

This is the determinant, product and cost bookkeeping only: the theta lifts, Hecke operators,
grid periods and tidy data are not re-proved here.

Zero `sorry`, zero custom axioms.
-/

namespace Stage12RowVolumeCrudeRows

open Matrix Finset

/- ============================================================================
   SECTION 1: ROW VOLUME (`New/Rows/RowVolume.lean`)
   ============================================================================ -/

/-- Theorem S12-1 (matrix form of `normDet_sq_eq_pow_mul_det`, `RowVolume.lean:15-19`):
    if the Gram matrix of `u` is `a • S`, then `det (uᴴ * u) = a ^ card n * det S`. -/
theorem stage12_det_gram_eq_pow_mul_det {R m n : Type*} [CommRing R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq n] (u : Matrix m n R) (S : Matrix n n R) (a : R)
    (h : uᴴ * u = a • S) : det (uᴴ * u) = a ^ Fintype.card n * det S := by
  rw [h, det_smul]

/-- Theorem S12-2 (shape of the algebra closing `Data.volume_iota_eq_prod_liftVolume`,
    `RowVolume.lean:52-58`, over an arbitrary field and without the norms used upstream):
    if the total volume is `Z = c ^ D * ∏ dS j` and each single-lift volume is
    `lam j = a j ^ D * dS j` with `a j ≠ 0`, then `Z = (c / ∏ a j) ^ D * ∏ lam j`. -/
theorem stage12_volume_factorisation {K ι : Type*} [Field K] (s : Finset ι) (D : ℕ) (c Z : K)
    (a dS lam : ι → K) (ha : ∀ j ∈ s, a j ≠ 0)
    (hlam : ∀ j ∈ s, lam j = a j ^ D * dS j) (hZ : Z = c ^ D * ∏ j ∈ s, dS j) :
    Z = (c / ∏ j ∈ s, a j) ^ D * ∏ j ∈ s, lam j := by
  have hA : (∏ j ∈ s, a j) ^ D ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr ha)
  have hprod : ∏ j ∈ s, lam j = (∏ j ∈ s, a j) ^ D * ∏ j ∈ s, dS j := by
    rw [Finset.prod_congr rfl hlam, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [hZ, hprod, div_pow, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hA]

/-- Theorem S12-3 (consistency of the factorised form with the non-vanishing clause of
    `Data.volume_iota_eq_prod_liftVolume`, `RowVolume.lean:37-38`): a volume of the form
    `c ^ D * ∏ dS j` is non-zero when the constant and all factors are. Upstream proves the
    non-vanishing differently, from injectivity of the lift (`RowVolume.lean:50-51`). -/
theorem stage12_volume_ne_zero {K ι : Type*} [Field K] (s : Finset ι) (D : ℕ) (c Z : K)
    (dS : ι → K) (hc : c ≠ 0) (hdS : ∀ j ∈ s, dS j ≠ 0) (hZ : Z = c ^ D * ∏ j ∈ s, dS j) :
    Z ≠ 0 := by
  rw [hZ]
  exact mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.mpr hdS)

/- ============================================================================
   SECTION 2: CRUDE-ROW ROUTE COST (`New/Exchange/CrudeRows.lean`)
   ============================================================================ -/

/-- Theorem S12-4 (cost of the climb, `CrudeRows.lean:52, 109`): the step costs `4 * i + 2` of
    `Data.hasRoute_succ` sum to the cost `2 * j * j` of `Data.gridPeriod_climb`. -/
theorem stage12_route_cost_sum (j : ℕ) : ∑ i ∈ Finset.range j, (4 * i + 2) = 2 * j * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Theorem S12-5 (the induction of `Data.gridPeriod_climb`, `CrudeRows.lean:109-114`): a cost
    function with `cost 0 = 0` that grows by at most `4 * j + 2` at step `j` satisfies
    `cost j ≤ 2 * j * j`. -/
theorem stage12_route_cost_le (cost : ℕ → ℕ) (h0 : cost 0 = 0)
    (hstep : ∀ j, cost (j + 1) ≤ cost j + (4 * j + 2)) (j : ℕ) : cost j ≤ 2 * j * j := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    calc cost (j + 1) ≤ cost j + (4 * j + 2) := hstep j
      _ ≤ 2 * j * j + (4 * j + 2) := Nat.add_le_add_right ih _
      _ = 2 * (j + 1) * (j + 1) := by ring

/-- Theorem S12-6 (composition of period divisors, `CrudeRows.lean:113-114`, `div_div`): if the
    old periods are multiples of `(T / d) / c`, they are multiples of `T / (d * c)`. -/
theorem stage12_period_div_comp {K : Type*} [Field K] (T c d β x : K)
    (h : x = β * (T / d / c)) : x = β * (T / (d * c)) := by
  rw [h, div_div]

/-- Theorem S12-7 (size of the clearing integer, `CrudeRows.lean:126, 134-135`,
    `le_exp_of_log_le` + `log_prod`): a product of positive reals whose logarithms are bounded by
    `c i` is at most `exp (∑ c i)`. -/
theorem stage12_prod_le_exp_sum {ι : Type*} (s : Finset ι) (f c : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (h : ∀ i ∈ s, Real.log (f i) ≤ c i) :
    ∏ i ∈ s, f i ≤ Real.exp (∑ i ∈ s, c i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i hi => (hf i hi).le)
    (fun i hi => (Real.log_le_iff_le_exp (hf i hi)).mp (h i hi))

end Stage12RowVolumeCrudeRows
