import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stage 10: Local Statement — Size Bound and Divisibility of the Lift Chain (Box #5)

This file extracts and simplifies the quantitative core of
`grh-compact/src/New/Columns/LocalStatement.lean` (`Data.weylNormSq_Bmu_le`,
`Data.IsMarked.hasType_prod_markOperator_pow`, `Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked`,
`Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul`,
`Data.exists_indexDvd_Bmu_divisible`): the gauge (a `p`-adic size, here a real number bounded by a
real power of `p`) of the chain of lifts `B_μ φ`, the index of the sublattice on which the
divisibility holds, and the archimedean size of `B_μ φ`.

This is the valuation and exponent arithmetic only: the Hecke transfer, mark operators, jets and
the lattices themselves are not re-proved here.

Zero `sorry`, zero custom axioms.
-/

namespace Stage10Box5LocalStatement

open Finset

/-- Theorem S10-1 (the step `k` of `Data.exists_indexDvd_Bmu_divisible`,
    `LocalStatement.lean:289-291`): if the gauge `g` of a form is at most `p ^ c` and `c ≤ -β`,
    then the gauge `p ^ β * g` of `p ^ (-β) • form` (as `‖p‖ = p⁻¹`) is at most `1`. -/
theorem stage10_integral_of_gaugeLe {p g c : ℝ} {β : ℤ} (hp : 1 < p)
    (hg : g ≤ p ^ c) (hc : c ≤ -(β : ℝ)) : p ^ (β : ℝ) * g ≤ 1 := by
  have hp0 : 0 < p := lt_trans one_pos hp
  calc p ^ (β : ℝ) * g ≤ p ^ (β : ℝ) * p ^ c :=
        mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hp0.le _)
    _ = p ^ ((β : ℝ) + c) := (Real.rpow_add hp0 _ _).symm
    _ ≤ p ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
    _ = 1 := Real.rpow_zero p

/-- Theorem S10-2 (`Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul`, `LocalStatement.lean:270-276`):
    if `B_μ v` has gauge at most `p ^ (m * c + L - G)` (collision sum `c`, loss `L`, gain `G`) and
    the jet exponent `j` is at least `m * c`, then `B_μ (p ^ j • v)` has gauge at most
    `p ^ (L - G)`. -/
theorem stage10_gaugeLe_pow_jet_smul {p g m c L G : ℝ} (j : ℕ) (hp : 1 < p)
    (hj : m * c ≤ (j : ℝ)) (hg : g ≤ p ^ (m * c + L - G)) :
    p ^ (-(j : ℝ)) * g ≤ p ^ (L - G) := by
  have hp0 : 0 < p := lt_trans one_pos hp
  calc p ^ (-(j : ℝ)) * g ≤ p ^ (-(j : ℝ)) * p ^ (m * c + L - G) :=
        mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hp0.le _)
    _ = p ^ (-(j : ℝ) + (m * c + L - G)) := (Real.rpow_add hp0 _ _).symm
    _ ≤ p ^ (L - G) := Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)

/-- Theorem S10-3 (threshold arithmetic of `Data.exists_indexDvd_Bmu_divisible` for a non-split
    prime, `LocalStatement.lean:285-286, 292, 297-298`): for real gain `G` and loss `L` with
    allowed loss `3 * L`, an integer `β < G - 3 * L + 1` and `1 ≤ L` give `2 * L - G ≤ -β`. -/
theorem stage10_threshold {G L : ℝ} {β : ℤ} (hβ : (β : ℝ) < G - 3 * L + 1) (hL : 1 ≤ L) :
    2 * L - G ≤ -(β : ℝ) := by
  linarith

/-- Theorem S10-3b (the same threshold for the jet piece, `LocalStatement.lean:303`): under the
    hypotheses of S10-3 also `L - G ≤ -β`. -/
theorem stage10_threshold_jet {G L : ℝ} {β : ℤ} (hβ : (β : ℝ) < G - 3 * L + 1) (hL : 1 ≤ L) :
    L - G ≤ -(β : ℝ) := by
  linarith

/-- Theorem S10-4 (marked case of `Data.exists_indexDvd_Bmu_divisible`,
    `LocalStatement.lean:252-260, 299-303`): a form of gauge at most `p ^ (2 * L - G)` becomes
    integral after scaling by `p ^ (-β)`, for every integer `β < G - 3 * L + 1` when `1 ≤ L`. -/
theorem stage10_marked_divisible {p g G L : ℝ} {β : ℤ} (hp : 1 < p)
    (hβ : (β : ℝ) < G - 3 * L + 1) (hL : 1 ≤ L)
    (hg : g ≤ p ^ (2 * L - G)) : p ^ (β : ℝ) * g ≤ 1 :=
  stage10_integral_of_gaugeLe hp hg (stage10_threshold hβ hL)

/-- Theorem S10-4b (jet piece of the marked case, `LocalStatement.lean:270-276, 303`): if
    `B_μ v` has gauge at most `p ^ (m * c + L - G)` and `m * c ≤ j`, then the gauge
    `p ^ (-j) * g` of `B_μ (p ^ j • v)` becomes integral after scaling by `p ^ (-β)`. -/
theorem stage10_jet_divisible {p g m c G L : ℝ} {β : ℤ} (j : ℕ) (hp : 1 < p)
    (hβ : (β : ℝ) < G - 3 * L + 1) (hL : 1 ≤ L) (hj : m * c ≤ (j : ℝ))
    (hg : g ≤ p ^ (m * c + L - G)) : p ^ (β : ℝ) * (p ^ (-(j : ℝ)) * g) ≤ 1 :=
  stage10_integral_of_gaugeLe hp (stage10_gaugeLe_pow_jet_smul j hp hj hg)
    (stage10_threshold_jet hβ hL)

/-- Theorem S10-5 (ultrametric sum, `LocalStatement.lean:301-303`, `add_mem`): if the gauge of
    a sum is at most the larger gauge and both summands are integral, the sum is integral. -/
theorem stage10_integral_add {a b s : ℝ} (hs : s ≤ max a b) (ha : a ≤ 1) (hb : b ≤ 1) :
    s ≤ 1 :=
  le_trans hs (max_le ha hb)

/-- Theorem S10-6 (`HasType.prod` + `Data.IsMarked.hasType_prod_markOperator_pow`,
    `LocalStatement.lean:233-240`): if each factor has index dividing `p ^ c i` with `c i ≤ C`,
    the product of the indices divides `p ^ e` for some `e ≤ #s * C`. -/
theorem stage10_index_prod_dvd {ι : Type*} (s : Finset ι) (p C : ℕ) (c idx : ι → ℕ)
    (h : ∀ i ∈ s, idx i ∣ p ^ c i) (hc : ∀ i ∈ s, c i ≤ C) :
    ∃ e, e ≤ s.card * C ∧ ∏ i ∈ s, idx i ∣ p ^ e := by
  refine ⟨∑ i ∈ s, c i, ?_, ?_⟩
  · calc ∑ i ∈ s, c i ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hc
      _ = s.card * C := by rw [Finset.sum_const, smul_eq_mul]
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ h

/-- Theorem S10-7 (size bound along the chain, `Data.weylNormSq_Bmu_le`,
    `LocalStatement.lean:201-226`): if the squared size starts at most `exp B` and step `j`
    multiplies it by at most `exp (s j)`, then after `m` steps it is at most
    `exp (B + ∑_{j < m} s j)`. -/
theorem stage10_size_chain (N s : ℕ → ℝ) {B : ℝ} (h0 : N 0 ≤ Real.exp B)
    (hstep : ∀ j, N (j + 1) ≤ Real.exp (s j) * N j) (m : ℕ) :
    N m ≤ Real.exp (B + ∑ j ∈ Finset.range m, s j) := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    calc N (m + 1) ≤ Real.exp (s m) * N m := hstep m
      _ ≤ Real.exp (s m) * Real.exp (B + ∑ j ∈ Finset.range m, s j) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = Real.exp (B + ∑ j ∈ Finset.range (m + 1), s j) := by
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1
          ring

/-- Theorem S10-8 (the gain term of `Data.weylNormSq_Bmu_le`, `LocalStatement.lean:203`):
    `exp (2 * ∑_p gain(p) * log p) = ∏_p p ^ (2 * gain(p))`. -/
theorem stage10_exp_gain_sum (s : Finset ℕ) (gain : ℕ → ℕ) (hp : ∀ p ∈ s, 0 < p) :
    Real.exp (2 * ∑ p ∈ s, (gain p : ℝ) * Real.log p) = ∏ p ∈ s, (p : ℝ) ^ (2 * gain p) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl (fun p hps => ?_)
  have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp p hps
  have hrw : 2 * ((gain p : ℝ) * Real.log p) = ((2 * gain p : ℕ) : ℝ) * Real.log p := by
    push_cast
    ring
  rw [hrw, Real.exp_nat_mul, Real.exp_log hpos]

end Stage10Box5LocalStatement
