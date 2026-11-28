import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 11: Filling Theorem — Second-Moment Spread Bound (Box #6)

This file extracts and simplifies the counting core of
`grh-compact/src/New/Filling/FillingTheorem.lean` (`Data.ramifiedColumns_fill_rows`,
`Data.finrank_rows_ne_zero`) and of the averaging step of
`grh-compact/src/New/Filling/Moments.lean` (`Fits.exists_translate_finrank_comap_le`): a bound on
the average over the level group of the dimensions `d s` of the preimages of a subspace produces
one translate `s` that is spread, and spreading forces the rows to be non-zero.

This is the averaging and dimension arithmetic only: the Petersson formula, the amplitude sums and
the Hilbert-Schmidt variance inequality are not re-proved here.

Zero `sorry`, zero custom axioms.
-/

namespace Stage11Box6FillingSpread

open Finset

/-- Theorem S11-1 (averaging step, `Moments.lean:319-323`, `exists_le_of_sum_le`): if for every
    translate `s` the dimension `d s` satisfies `d s - ε - r s ≤ m s` (the variance inequality
    `finrank_sub_le_re_inner_dyadSum`), and the remainders `r` and second moments `m` have averages
    at most `R` and `M`, then some translate has `d s ≤ ε + R + M`. -/
theorem stage11_exists_translate_le {S : Type*} (G : Finset S) (hG : G.Nonempty)
    (d r m : S → ℝ) {ε R M : ℝ}
    (hvar : ∀ s ∈ G, d s - ε - r s ≤ m s)
    (hr : ∑ s ∈ G, r s ≤ (G.card : ℝ) * R)
    (hm : ∑ s ∈ G, m s ≤ (G.card : ℝ) * M) :
    ∃ s ∈ G, d s ≤ ε + R + M := by
  by_contra hcon
  have hlt : ∀ s ∈ G, ε + R + M < d s := by
    intro s hs
    by_contra hle
    exact hcon ⟨s, hs, not_lt.mp hle⟩
  have hsum_lt : ∑ _s ∈ G, (ε + R + M) < ∑ s ∈ G, d s := Finset.sum_lt_sum_of_nonempty hG hlt
  have hsum_le : ∑ s ∈ G, d s ≤ ∑ s ∈ G, (ε + r s + m s) :=
    Finset.sum_le_sum (fun s hs => by linarith [hvar s hs])
  have hsplit : ∑ s ∈ G, (ε + r s + m s) = (G.card : ℝ) * ε + ∑ s ∈ G, r s + ∑ s ∈ G, m s := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hconst : ∑ _s ∈ G, (ε + R + M) = (G.card : ℝ) * (ε + R + M) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst] at hsum_lt
  rw [hsplit] at hsum_le
  have hexp : (G.card : ℝ) * (ε + R + M) = (G.card : ℝ) * ε + (G.card : ℝ) * R + (G.card : ℝ) * M := by
    ring
  linarith

/-- Theorem S11-2 (comparison of the two thresholds of
    `Fits.exists_translate_finrank_comap_le`): the averaged bound `D / 2 * (1 + 9 * η₀ + φ)`
    (`Moments.lean:319-320`, `η₀ = b⁻⁴`) is at most the spread threshold
    `((1 + φ) / 2 + 19 / 2 * η₀) * D` (`Moments.lean:307`), with slack `5 * η₀ * D`. -/
theorem stage11_spread_form {D φ η₀ : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η₀) :
    D / 2 * (1 + 9 * η₀ + φ) ≤ ((1 + φ) / 2 + 19 / 2 * η₀) * D := by
  have h : ((1 + φ) / 2 + 19 / 2 * η₀) * D - D / 2 * (1 + 9 * η₀ + φ) = 5 * (η₀ * D) := by ring
  have h5 : 0 ≤ 5 * (η₀ * D) := mul_nonneg (by norm_num) (mul_nonneg hη hD)
  linarith

/-- Theorem S11-3 (absorbing the errors, `FillingTheorem.lean:35-38`): if the translate satisfies
    the spread bound with error `η₁`, the ramifying operator costs a further `η₂ * D`
    (`ramifyingOp_finrank_comap_and_short`, `ChainValuation.lean:236-238`, with
    `η₂ = #s * (N - 1)⁻¹`), and `η₁ + η₂ ≤ η`, then the ramified columns satisfy the spread bound
    with error `η`. -/
theorem stage11_absorb_errors {x y D φ η₁ η₂ η : ℝ} (hD : 0 ≤ D)
    (hx : x ≤ ((1 + φ) / 2 + η₁) * D) (hy : y ≤ x + η₂ * D) (hη : η₁ + η₂ ≤ η) :
    y ≤ ((1 + φ) / 2 + η) * D := by
  have h1 : y ≤ ((1 + φ) / 2 + (η₁ + η₂)) * D := by
    have : ((1 + φ) / 2 + (η₁ + η₂)) * D = ((1 + φ) / 2 + η₁) * D + η₂ * D := by ring
    linarith
  have h2 : ((1 + φ) / 2 + (η₁ + η₂)) * D ≤ ((1 + φ) / 2 + η) * D :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  linarith

/-- Theorem S11-4 (a numeric instance of the absorption at `FillingTheorem.lean:38`, which
    upstream closes with `le_of_hasLogBound`): once `19 ≤ b ^ 2`, the second-moment error
    `19 / 2 * b⁻⁴` is at most half of the target error `b⁻²` of `FillingTheorem.lean:23`. -/
theorem stage11_error_le_half {b : ℝ} (hb : 19 ≤ b ^ 2) :
    19 / 2 * (b ^ 4)⁻¹ ≤ 1 / 2 * (b ^ 2)⁻¹ := by
  have hx : (0 : ℝ) < b ^ 2 := lt_of_lt_of_le (by norm_num) hb
  have hi0 : 0 ≤ (b ^ 2)⁻¹ := inv_nonneg.mpr hx.le
  have h4 : (b ^ 4)⁻¹ = (b ^ 2)⁻¹ * (b ^ 2)⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  have h19 : 19 * (b ^ 2)⁻¹ ≤ 1 := by
    calc 19 * (b ^ 2)⁻¹ ≤ b ^ 2 * (b ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hb hi0
      _ = 1 := mul_inv_cancel₀ hx.ne'
  have h2 : (b ^ 2)⁻¹ * (19 * (b ^ 2)⁻¹) ≤ (b ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left h19 hi0
  rw [h4]
  have h3 : 19 / 2 * ((b ^ 2)⁻¹ * (b ^ 2)⁻¹) = 1 / 2 * ((b ^ 2)⁻¹ * (19 * (b ^ 2)⁻¹)) := by ring
  rw [h3]
  linarith

/-- Theorem S11-4b (total error, `FillingTheorem.lean:23, 38`): if moreover the cost
    `k * (N - 1)⁻¹` of the ramifying operator on `k` places is at most the other half of `b⁻²`
    (a hypothesis here), the two errors together are at most `b⁻²`. -/
theorem stage11_total_error_le {b N k : ℝ} (hb : 19 ≤ b ^ 2)
    (hk : k * (N - 1)⁻¹ ≤ 1 / 2 * (b ^ 2)⁻¹) :
    19 / 2 * (b ^ 4)⁻¹ + k * (N - 1)⁻¹ ≤ (b ^ 2)⁻¹ := by
  have h := stage11_error_le_half hb
  linarith

/-- Theorem S11-5 (what spreading keeps, header of `FillingTheorem.lean:5`): a translate whose
    preimage of `F` has dimension `d ≤ ((1 + φ) / 2 + η) * D` keeps, modulo `F`, columns of
    dimension at least `((1 - φ) / 2 - η) * D`. -/
theorem stage11_kept_dimension {d D φ η : ℝ} (hd : d ≤ ((1 + φ) / 2 + η) * D) :
    ((1 - φ) / 2 - η) * D ≤ D - d := by
  have h : D - ((1 + φ) / 2 + η) * D = ((1 - φ) / 2 - η) * D := by ring
  linarith

/-- Theorem S11-6 (`Data.finrank_rows_ne_zero`, `FillingTheorem.lean:45-47`): if the columns are
    non-zero (`0 < D`) and the spread error is `η < 1 / 2`, the rows cannot be zero: for zero rows
    and `F = ⊤` the share `φ` is `0` and the preimage is everything, so spreading would give
    `D ≤ ((1 + 0) / 2 + η) * D`. -/
theorem stage11_rows_ne_zero {D η : ℝ} (hD : 0 < D) (hη : η < 1 / 2) :
    ¬ (D ≤ ((1 + 0) / 2 + η) * D) := by
  intro h
  have hpos : 0 < (1 / 2 - η) * D := mul_pos (sub_pos.mpr hη) hD
  have heq : D - ((1 + 0) / 2 + η) * D = (1 / 2 - η) * D := by ring
  linarith

end Stage11Box6FillingSpread
