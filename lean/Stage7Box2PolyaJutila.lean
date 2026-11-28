import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stage 7 (Path B — Box #2 Core): Pólya–Vinogradov & Jutila Zero-Density Engine

This file translates and proves the core quantitative analytic engines of **Box #2** (the final
Tier-1 classical analytic box) from `lsernau/grh-lean` (`grh-compact`):
1. **Pólya–Vinogradov (`Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean:30-63`)**:
   - `stage7_divisor_count_le_two_sqrt`: `d(r) ≤ 2 √r` via complementary divisors `≤ √r`.
   - `stage7_polya_vinogradov_sieve_step`: Möbius sieving of a primitive character bound
     `√M (1 + log q)` over `r.divisors` (`q = M * r`) yields `2 √q (1 + log q)`.
   - `stage7_harmonic_le_one_add_log`: `∑_{k=1}^M 1/k ≤ 1 + log M`.
   - `stage7_polya_vinogradov_primitive_sum_step`: paired `1/k + 1/(M-k)` sum collapses the
     Fourier/Gauss-sum `1 / (2 sin(π k / M))` bound to `√M (1 + log M)`.
2. **Jutila Zero-Density (`Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25-69, 147-173`)**:
   - `stage7_three_lines_exponent_bound`: Hadamard three-lines interpolation on `1/2 + 9η ≤ Re s`
     converts `C * T^(4η) * T^(-(Re s - 1/2)/(3/2))` into `C / T^(2η)`.
   - `stage7_jutila_zero_density_count`: Markov counting over `Ioc 0 x` with `T^2 = M * x` yields
     `#S ≤ (2 C M^(1 - η/2)) * x^(1 - η/2)`.

Zero `sorry`, zero custom axioms.
-/

namespace Stage7Box2PolyaJutila

open Real Finset

/- ============================================================================
   SECTION 1: PÓLYA–VINOGRADOV DIVISOR SIEVING & HARMONIC BOUND
   Translated from `Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean` (L30-63)
   ============================================================================ -/

/-- Theorem B2-1 (Divisor Count Bound `d(r) ≤ 2 √r`, `PolyaVinogradov.lean:38-43`):
    Every divisor `d` of `r` has either `d ≤ ⌊√r⌋` or `r / d ≤ ⌊√r⌋`, so
    `(r.divisors.card : ℝ) ≤ 2 * Real.sqrt r`. -/
theorem stage7_divisor_count_le_two_sqrt (r : ℕ) :
    (r.divisors.card : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
  have hsub : r.divisors ⊆
      Finset.Ioc 0 (Nat.sqrt r) ∪ (Finset.Ioc 0 (Nat.sqrt r)).image (fun d => r / d) := by
    intro d hd
    have ⟨hdvd, hr0⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hr0)
    rcases le_or_gt d (Nat.sqrt r) with hle | hgt
    · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hd_pos, hle⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨r / d, ?_, Nat.div_div_self hdvd hr0⟩
      have hq_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd) hd_pos
      have hq_le : r / d ≤ Nat.sqrt r := by
        rw [Nat.le_sqrt]
        have hmul : (r / d) * d = r := Nat.div_mul_cancel hdvd
        have hlt_sq : r < d * d := by
          have := Nat.lt_succ_sqrt r
          have hd_ge : Nat.sqrt r + 1 ≤ d := hgt
          calc r < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
            _ ≤ d * d := Nat.mul_le_mul hd_ge hd_ge
        have hq_lt_d : r / d < d := by
          by_contra hge
          push_neg at hge
          have : d * d ≤ (r / d) * d := Nat.mul_le_mul_right d hge
          omega
        calc (r / d) * (r / d) ≤ (r / d) * d := Nat.mul_le_mul_left _ (le_of_lt hq_lt_d)
          _ = r := hmul
      exact Finset.mem_Ioc.mpr ⟨hq_pos, hq_le⟩
  have hcard_nat : r.divisors.card ≤ 2 * Nat.sqrt r := by
    calc r.divisors.card
        ≤ (Finset.Ioc 0 (Nat.sqrt r) ∪ (Finset.Ioc 0 (Nat.sqrt r)).image (fun d => r / d)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Ioc 0 (Nat.sqrt r)).card +
            ((Finset.Ioc 0 (Nat.sqrt r)).image (fun d => r / d)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Ioc 0 (Nat.sqrt r)).card + (Finset.Ioc 0 (Nat.sqrt r)).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Nat.sqrt r := by simp [two_mul]
  have hsqrt_le : (Nat.sqrt r : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le r
    have hsq_r : ((Nat.sqrt r : ℝ) * (Nat.sqrt r : ℝ)) ≤ (r : ℝ) := by exact_mod_cast hsq
    simpa [sq] using hsq_r
  have hcard_r : (r.divisors.card : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := by exact_mod_cast hcard_nat
  linarith

/-- Theorem B2-2 (Pólya–Vinogradov Sieve Step, `PolyaVinogradov.lean:36-41`):
    If `q = M * r` with `1 ≤ q` and a sieved sum over `r.divisors` has each term bounded by
    `√M * (1 + log q)`, then the total sum is bounded by `2 * √q * (1 + log q)`. -/
theorem stage7_polya_vinogradov_sieve_step {q M r : ℕ} (hq : q = M * r) (hq1 : 1 ≤ q)
    {S : ℝ} (hS : S ≤ (r.divisors.card : ℝ) * (Real.sqrt (M : ℝ) * (1 + Real.log (q : ℝ)))) :
    S ≤ 2 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hlog_nonneg : 0 ≤ 1 + Real.log (q : ℝ) := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith [Real.log_nonneg hq_ge1]
  have hfac_nonneg : 0 ≤ Real.sqrt (M : ℝ) * (1 + Real.log (q : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) hlog_nonneg
  have hdiv := stage7_divisor_count_le_two_sqrt r
  have h1 : (r.divisors.card : ℝ) * (Real.sqrt (M : ℝ) * (1 + Real.log (q : ℝ))) ≤
      (2 * Real.sqrt (r : ℝ)) * (Real.sqrt (M : ℝ) * (1 + Real.log (q : ℝ))) :=
    mul_le_mul_of_nonneg_right hdiv hfac_nonneg
  have hsqrt_mul : Real.sqrt (r : ℝ) * Real.sqrt (M : ℝ) = Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg r), hq, Nat.cast_mul, mul_comm]
  have h2 : (2 * Real.sqrt (r : ℝ)) * (Real.sqrt (M : ℝ) * (1 + Real.log (q : ℝ))) =
      2 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    calc (2 * Real.sqrt (r : ℝ)) * (Real.sqrt (M : ℝ) * (1 + Real.log (q : ℝ)))
        = 2 * (Real.sqrt (r : ℝ) * Real.sqrt (M : ℝ)) * (1 + Real.log (q : ℝ)) := by ring
      _ = 2 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by rw [hsqrt_mul]
  linarith

/-- Theorem B2-3 (Harmonic Sum Bound, `PolyaVinogradov.lean:52`):
    For every `M ≥ 1`, `∑_{k=1}^M (1 / k) ≤ 1 + log M`. -/
theorem stage7_harmonic_le_one_add_log :
    ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Finset.Icc 1 M, ((k : ℝ)⁻¹) ≤ 1 + Real.log (M : ℝ) := by
  intro M hM
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hih := ih hm1
      have hlog_step : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hratio : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at hratio
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          field_simp [ne_of_gt hm1_pos]
        linarith
      linarith

/-- Theorem B2-4 (Primitive Pólya–Vinogradov Paired Reciprocal Sum, `PolyaVinogradov.lean:46-54`):
    For `M ≥ 2`, the paired Fourier-inversion sum
    `∑_{k=1}^{M-1} (√M / 2) * (k⁻¹ + (M - k)⁻¹)` is bounded by `√M * (1 + log M)`. -/
theorem stage7_polya_vinogradov_primitive_sum_step {M : ℕ} (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Icc 1 (M - 1), (Real.sqrt (M : ℝ) / 2) * (((k : ℝ)⁻¹) + (((M - k : ℕ) : ℝ)⁻¹)) ≤
      Real.sqrt (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hflip :
      ∑ k ∈ Finset.Icc 1 (M - 1), (((M - k : ℕ) : ℝ)⁻¹) =
      ∑ k ∈ Finset.Icc 1 (M - 1), ((k : ℝ)⁻¹) := by
    refine Finset.sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
    · intro k hk
      dsimp only
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨M - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hflip]
  have hsub : Finset.Icc 1 (M - 1) ⊆ Finset.Icc 1 M := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 (M - 1), ((k : ℝ)⁻¹) ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ)⁻¹) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
  have hharm := stage7_harmonic_le_one_add_log M (by omega)
  have hcomb :
      (Real.sqrt (M : ℝ) / 2) *
        (∑ k ∈ Finset.Icc 1 (M - 1), ((k : ℝ)⁻¹) + ∑ k ∈ Finset.Icc 1 (M - 1), ((k : ℝ)⁻¹)) =
      Real.sqrt (M : ℝ) * (∑ k ∈ Finset.Icc 1 (M - 1), ((k : ℝ)⁻¹)) := by
    ring
  rw [hcomb]
  exact mul_le_mul_of_nonneg_left (le_trans hsum_le hharm) (Real.sqrt_nonneg _)

/- ============================================================================
   SECTION 2: JUTILA THREE-LINES & ZERO-DENSITY COUNTING BOUND
   Translated from `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean` (L25-69, 147-173)
   ============================================================================ -/

/-- Theorem B2-5 (Three-Lines Interpolation Exponent Saving, `ZeroFreeTwist.lean:41-69`):
    If `0 < η`, `1 ≤ T`, `1 / 2 + 9 * η ≤ σ`, `0 < C`, and
    `y ≤ (C * (T ^ (2 * η)) ^ 2) * T ^ (-((σ - 1 / 2) / (3 / 2)))`, then
    `y ≤ C / T ^ (2 * η)` (since `4η - 6η = -2η`). -/
theorem stage7_three_lines_exponent_bound {C η T σ y : ℝ}
    (hC : 0 < C) (hη : 0 < η) (hT : 1 ≤ T) (hσ : 1 / 2 + 9 * η ≤ σ)
    (hinterp : y ≤ (C * (T ^ (2 * η)) ^ 2) * T ^ (-((σ - 1 / 2) / (3 / 2)))) :
    y ≤ C / T ^ (2 * η) := by
  have hT_pos : 0 < T := by linarith
  have hexp_le : -((σ - 1 / 2) / (3 / 2)) ≤ -(6 * η) := by linarith
  have hrpow_le : T ^ (-((σ - 1 / 2) / (3 / 2))) ≤ T ^ (-(6 * η)) :=
    Real.rpow_le_rpow_of_exponent_le hT hexp_le
  have hsq : (T ^ (2 * η)) ^ 2 = T ^ (4 * η) := by
    rw [sq, ← Real.rpow_add hT_pos]
    congr 1; ring
  have hcomb : (C * (T ^ (2 * η)) ^ 2) * T ^ (-(6 * η)) = C / T ^ (2 * η) := by
    rw [hsq, mul_assoc, ← Real.rpow_add hT_pos]
    have h46 : 4 * η + -(6 * η) = -(2 * η) := by ring
    rw [h46, Real.rpow_neg (le_of_lt hT_pos), div_eq_mul_inv]
  have hmul : (C * (T ^ (2 * η)) ^ 2) * T ^ (-((σ - 1 / 2) / (3 / 2))) ≤
      (C * (T ^ (2 * η)) ^ 2) * T ^ (-(6 * η)) :=
    mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  linarith

/-- Theorem B2-6 (Jutila Zero-Density Markov Count, `ZeroFreeTwist.lean:155-173`):
    If `S ⊆ Finset.Ioc 0 x` is a set of bad primes `d` each forcing `T ^ (2 * η) ≤ tailSum d`
    (with `tailSum d ≥ 0` for all `d`), while `∑_{d ∈ Ioc 0 x} tailSum d ≤ 2 * C * T ^ (2 + η)`
    and `T ^ 2 = M * x` (`0 < T`, `0 < M`, `0 < x`, `0 < η`, `0 ≤ C`), then
    `(S.card : ℝ) ≤ (2 * C * M ^ (1 - η / 2)) * x ^ (1 - η / 2)`. -/
theorem stage7_jutila_zero_density_count {x : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Ioc 0 x)
    {C η T M : ℝ} (hC : 0 ≤ C) (hT : 0 < T) (hM : 0 < M) (hx : 0 < (x : ℝ))
    (hT2 : T ^ 2 = M * (x : ℝ))
    (tailSum : ℕ → ℝ)
    (htail_nonneg : ∀ d ∈ Finset.Ioc 0 x, 0 ≤ tailSum d)
    (hbad : ∀ d ∈ S, T ^ (2 * η) ≤ tailSum d)
    (hmean : ∑ d ∈ Finset.Ioc 0 x, tailSum d ≤ 2 * C * T ^ (2 + η)) :
    (S.card : ℝ) ≤ (2 * C * M ^ (1 - η / 2)) * (x : ℝ) ^ (1 - η / 2) := by
  have hT2η_pos : 0 < T ^ (2 * η) := Real.rpow_pos_of_pos hT (2 * η)
  have hmarkov : (S.card : ℝ) * T ^ (2 * η) ≤ 2 * C * T ^ (2 + η) := by
    calc (S.card : ℝ) * T ^ (2 * η)
        = ∑ _d ∈ S, T ^ (2 * η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ S, tailSum d := Finset.sum_le_sum hbad
      _ ≤ ∑ d ∈ Finset.Ioc 0 x, tailSum d :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun d hd _ => htail_nonneg d hd)
      _ ≤ 2 * C * T ^ (2 + η) := hmean
  have hdiv : (S.card : ℝ) ≤ (2 * C * T ^ (2 + η)) / T ^ (2 * η) :=
    (le_div_iff₀ hT2η_pos).mpr hmarkov
  have hpow_simp : (2 * C * T ^ (2 + η)) / T ^ (2 * η) =
      (2 * C * M ^ (1 - η / 2)) * (x : ℝ) ^ (1 - η / 2) := by
    have hT_rpow : T ^ (2 + η) / T ^ (2 * η) = T ^ (2 - η) := by
      rw [← Real.rpow_sub hT]
      congr 1; ring
    have hT_eq : T ^ (2 - η) = (M * (x : ℝ)) ^ (1 - η / 2) := by
      have h1 : T ^ (2 - η) = (T ^ (2 : ℝ)) ^ (1 - η / 2) := by
        rw [← Real.rpow_mul (le_of_lt hT)]
        congr 1; ring
      have h2 : T ^ (2 : ℝ) = M * (x : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hT2]
      rw [h1, h2]
    rw [mul_div_assoc, hT_rpow, hT_eq, Real.mul_rpow (le_of_lt hM) (le_of_lt hx)]
    ring
  linarith

end Stage7Box2PolyaJutila
