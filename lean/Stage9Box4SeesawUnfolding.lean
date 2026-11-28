import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 9: Seesaw Unfolding — Cut Sums with Controlled Denominators (Box #4)

This file extracts and simplifies the arithmetic core of
`grh-compact/src/New/Seesaw/SeesawTheorem.lean` (`Data.exists_stage_cut`,
`Data.exists_isAdmissibleComb_unfolding`, feeding `Data.seesaw`): each unfolded period is a finite
sum over a cut `T` of cosets, weighted by reciprocals of cover multiplicities that divide a power
of the level norm `n`. Hence the coefficients acquire no denominators away from `n`, their size
grows by at most the cut bound per stage, and the combination is invariant under the level action.

This is the arithmetic core only: the adelic groups, theta kernels, Poincare series and the
measure-theoretic unfolding are not re-proved here.

Zero `sorry`, zero custom axioms.
-/

namespace Stage9Box4SeesawUnfolding

open Finset

/-- A rational `x` is integral away from `n` if `x * n ^ j` is an integer for some `j`
    (a rational model of `integralAway` membership used at `SeesawTheorem.lean:100-101`).
    For `n = 0` every rational is integral away from `n`, as upstream. -/
def IntegralAway (n : ℕ) (x : ℚ) : Prop := ∃ (a : ℤ) (j : ℕ), x * (n : ℚ) ^ j = a

/-- Theorem S9-1 (`div_mem_integralAway`, `SeesawTheorem.lean:101`, case `d = 1`):
    if the cover multiplicity `c` divides a power of `n`, then `1 / c` is integral away from `n`. -/
theorem stage9_integralAway_inv_of_dvd_pow {n c j : ℕ} (h : c ∣ n ^ j) :
    IntegralAway n ((c : ℚ)⁻¹) := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    exact ⟨0, 0, by simp⟩
  · obtain ⟨d, hd⟩ := h
    refine ⟨(d : ℤ), j, ?_⟩
    have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have hd' : (n : ℚ) ^ j = (c : ℚ) * (d : ℚ) := by exact_mod_cast hd
    rw [hd', ← mul_assoc, inv_mul_cancel₀ hc', one_mul]
    simp

/-- Theorem S9-2: sums of rationals integral away from `n` are integral away from `n`. -/
theorem stage9_integralAway_add {n : ℕ} {x y : ℚ}
    (hx : IntegralAway n x) (hy : IntegralAway n y) : IntegralAway n (x + y) := by
  obtain ⟨a, i, ha⟩ := hx
  obtain ⟨b, j, hb⟩ := hy
  refine ⟨a * (n : ℤ) ^ j + b * (n : ℤ) ^ i, i + j, ?_⟩
  push_cast
  rw [pow_add]
  linear_combination (n : ℚ) ^ j * ha + (n : ℚ) ^ i * hb

/-- Theorem S9-3: products of rationals integral away from `n` are integral away from `n`. -/
theorem stage9_integralAway_mul {n : ℕ} {x y : ℚ}
    (hx : IntegralAway n x) (hy : IntegralAway n y) : IntegralAway n (x * y) := by
  obtain ⟨a, i, ha⟩ := hx
  obtain ⟨b, j, hb⟩ := hy
  refine ⟨a * b, i + j, ?_⟩
  push_cast
  rw [pow_add]
  linear_combination (y * (n : ℚ) ^ j) * ha + (a : ℚ) * hb

/-- Theorem S9-4 (`.of_sum`, `SeesawTheorem.lean:100`): finite sums stay integral away from `n`. -/
theorem stage9_integralAway_sum {α : Type*} {n : ℕ} (T : Finset α) (f : α → ℚ)
    (h : ∀ t ∈ T, IntegralAway n (f t)) : IntegralAway n (∑ t ∈ T, f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact stage9_integralAway_add (h a (Finset.mem_insert_self a s))
      (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

/-- Theorem S9-5 (denominator control of one unfolding stage, `SeesawTheorem.lean:98-101`):
    the cut sum `∑_{t ∈ T} c(t)⁻¹ * S(t)`, with every cover multiplicity `c(t)` dividing a power
    of `n` and every value `S(t)` integral away from `n`, is integral away from `n`. -/
theorem stage9_cut_sum_integralAway {α : Type*} {n : ℕ} (T : Finset α) (c : α → ℕ) (S : α → ℚ)
    (hc : ∀ t ∈ T, ∃ j, c t ∣ n ^ j) (hS : ∀ t ∈ T, IntegralAway n (S t)) :
    IntegralAway n (∑ t ∈ T, (c t : ℚ)⁻¹ * S t) := by
  refine stage9_integralAway_sum T _ (fun t ht => ?_)
  obtain ⟨j, hj⟩ := hc t ht
  exact stage9_integralAway_mul (stage9_integralAway_inv_of_dvd_pow hj) (hS t ht)

/-- Theorem S9-6 (size of one unfolding stage, in the spirit of `SeesawTheorem.lean:115, 122`,
    `sum_le_card_nsmul` + `Nat.cast_inv_le_one`): since `(c : ℚ)⁻¹ ≤ 1` for every natural `c`, the
    cut sum is bounded by `#T * B` when all values are bounded by `B`. -/
theorem stage9_cut_sum_abs_le {α : Type*} (T : Finset α) (c : α → ℕ) (S : α → ℚ) {B : ℚ}
    (hS : ∀ t ∈ T, |S t| ≤ B) :
    |∑ t ∈ T, (c t : ℚ)⁻¹ * S t| ≤ (T.card : ℚ) * B := by
  have hterm : ∀ t ∈ T, |(c t : ℚ)⁻¹ * S t| ≤ B := by
    intro t ht
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (hS t ht)
    rcases Nat.eq_zero_or_pos (c t) with hc0 | hcpos
    · simpa [hc0] using hB
    have h1 : (1 : ℚ) ≤ (c t : ℚ) := by exact_mod_cast hcpos
    have hpos : (0 : ℚ) < (c t : ℚ) := lt_of_lt_of_le one_pos h1
    have h0 : (0 : ℚ) ≤ (c t : ℚ)⁻¹ := inv_nonneg.mpr hpos.le
    have hinv : (c t : ℚ)⁻¹ ≤ 1 := by
      calc (c t : ℚ)⁻¹ = (c t : ℚ)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (c t : ℚ)⁻¹ * (c t : ℚ) := mul_le_mul_of_nonneg_left h1 h0
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    rw [abs_mul, abs_of_nonneg h0]
    calc (c t : ℚ)⁻¹ * |S t| ≤ 1 * B := mul_le_mul hinv (hS t ht) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  calc |∑ t ∈ T, (c t : ℚ)⁻¹ * S t| ≤ ∑ t ∈ T, |(c t : ℚ)⁻¹ * S t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ T, B := Finset.sum_le_sum hterm
    _ = (T.card : ℚ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Theorem S9-7 (one stage costs one factor of the cut bound, `SeesawTheorem.lean:115-122`):
    if the cut has at most `C` cosets, the stage multiplies the size bound by at most `C`. -/
theorem stage9_cut_sum_stage_bound {α : Type*} (T : Finset α) (c : α → ℕ) (S : α → ℚ) {B C : ℚ}
    (hB : 0 ≤ B) (hT : (T.card : ℚ) ≤ C) (hS : ∀ t ∈ T, |S t| ≤ B) :
    |∑ t ∈ T, (c t : ℚ)⁻¹ * S t| ≤ C * B :=
  le_trans (stage9_cut_sum_abs_le T c S hS) (mul_le_mul_of_nonneg_right hT hB)

/-- Theorem S9-8 (the abstract size recurrence behind the bound `cutBound ^ k` after `k` stages
    in the induction of `Data.exists_isAdmissibleComb_unfolding`, `SeesawTheorem.lean:90-104`):
    a sequence with `b 0 ≤ 1` and `b (k + 1) ≤ C * b k` satisfies `b k ≤ C ^ k`. -/
theorem stage9_size_le_cutBound_pow (b : ℕ → ℚ) {C : ℚ} (hC : 0 ≤ C) (h0 : b 0 ≤ 1)
    (hstep : ∀ k, b (k + 1) ≤ C * b k) (k : ℕ) : b k ≤ C ^ k := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    calc b (k + 1) ≤ C * b k := hstep k
      _ ≤ C * C ^ k := mul_le_mul_of_nonneg_left ih hC
      _ = C ^ (k + 1) := by ring

/-- Theorem S9-9 (invariance under the level action, `SeesawTheorem.lean:124-125`,
    `sum_equiv (toPerm _)` + `coverMultiplicity_smul`): if a permutation `σ` stabilises the cut
    `T` and preserves the multiplicities, the weighted cut sum of `S ∘ σ` equals that of `S`. -/
theorem stage9_cut_sum_perm_invariant {α : Type*} (T : Finset α) (σ : Equiv.Perm α)
    (c : α → ℕ) (S : α → ℚ) (hT : ∀ t, t ∈ T ↔ σ t ∈ T) (hc : ∀ t, c (σ t) = c t) :
    ∑ t ∈ T, (c t : ℚ)⁻¹ * S (σ t) = ∑ t ∈ T, (c t : ℚ)⁻¹ * S t :=
  Finset.sum_equiv σ hT (fun t _ => by rw [hc t])

/-- Theorem S9-10 (a numeric divisibility fact in the direction of the pro-`q` remark of the
    header, `SeesawTheorem.lean:16-17`, and of `exists_cut_coverMultiplicity_dvd`, used at
    `SeesawTheorem.lean:48, 59`): if `orbit * stab = G` (assumed here, not derived from a group
    action) and `G` divides a power of `n`, then `orbit` divides that power of `n`. -/
theorem stage9_orbit_card_dvd_pow {orbit stab G n j : ℕ} (h : orbit * stab = G)
    (hG : G ∣ n ^ j) : orbit ∣ n ^ j :=
  (Dvd.intro stab h).trans hG

end Stage9Box4SeesawUnfolding
