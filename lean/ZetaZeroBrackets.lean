import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Certified Riemann–Siegel Phase, Gram Points & Rational Zero Brackets (`RH-11`, `RH-12`)

Lightweight real-analytic companion to `ZetaZeroLocator.lean` (`RH-10`):

1. **`RH-11` (Riemann–Siegel $\vartheta(t)$, Gram Points & Riemann–von Mangoldt Identity):**
   - Defines `riemannSiegelThetaApprox t = (t / 2) * log (t / (2 * π)) - t / 2 - π / 8`.
   - Proves `riemannSiegelThetaApprox T / π + 1 = riemannVonMangoldtMain T`.
   - Proves strict monotonicity on `[2π, ∞)`, uniqueness of asymptotic Gram points $g_n \ge 2\pi$,
     and certified existence + uniqueness brackets for the first two Gram points:
     $g_0 \in [17, 19]$ ($\approx 17.8456$) and $g_1 \in [23, 24]$ ($\approx 23.1703$).
2. **`RH-12` (Certified Rational-Interval Zero Bracketing & Sign Changes for `γ₁`, `γ₂`, `γ₃`):**
   - Proves the general interval-arithmetic sign-change certification lemma from any approximation
     `Z_approx` with certified remainder bounds `err_a, err_b`.
   - Proves that on `[2π, 8π)` the Riemann–Siegel cutoff is `N = 1`, collapsing the main sum to
     `riemannSiegelMainN1 t = 2 * cos (riemannSiegelThetaApprox t)`.
   - Proves certified sign-change roots of `riemannSiegelMainN1` on `[14, 15]` (straddling
     $\gamma_1 \approx 14.1347$), `[20, 22]` (straddling $\gamma_2 \approx 21.0220$), and
     `[24, 26]` (root near $25.49$; note $8\pi \approx 25.1327$ lies inside `[24, 26]`, while
     the Riemann–Siegel remainder shifts the true third zero to $\gamma_3 \approx 25.0109$).

Zero `sorry`, zero custom axioms.
-/

namespace ZetaZeroBrackets

open Real Set

/- ============================================================================
   SECTION 1 (`RH-11`): RIEMANN–SIEGEL `ϑ(t)`, GRAM POINTS & `N(T)` IDENTITY
   ============================================================================ -/

/-- Main asymptotic of the Riemann–Siegel theta function:
    `ϑ_approx(t) = (t / 2) * log(t / (2π)) - t / 2 - π / 8`. -/
noncomputable def riemannSiegelThetaApprox (t : ℝ) : ℝ :=
  (t / 2) * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8

/-- Main term of the Riemann–von Mangoldt zero-counting function:
    `N_main(T) = (T / (2π)) * log(T / (2π e)) + 7/8`. -/
noncomputable def riemannVonMangoldtMain (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8

/-- Helper: `riemannSiegelThetaApprox` is continuous on any closed positive interval `[a, b]`. -/
private lemma continuousOn_thetaApprox {a b : ℝ} (ha : 0 < a) :
    ContinuousOn riemannSiegelThetaApprox (Set.Icc a b) := by
  unfold riemannSiegelThetaApprox
  refine ContinuousOn.sub (ContinuousOn.sub ?_ (continuousOn_id.div_const 2)) continuousOn_const
  refine ContinuousOn.mul (continuousOn_id.div_const 2) ?_
  refine ContinuousOn.log (continuousOn_id.div_const _) ?_
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  exact ne_of_gt (div_pos hx0 (mul_pos two_pos Real.pi_pos))

/-- Theorem RH-11a (Exact Riemann–Siegel to Riemann–von Mangoldt Identity):
    For every `T > 0`, `riemannSiegelThetaApprox T / π + 1 = riemannVonMangoldtMain T`.
    This explains Gram's Law: advancing by one Gram interval (`Δϑ = π`) advances `N_main(T)` by `1`. -/
theorem rh_11a_theta_eq_riemann_von_mangoldt {T : ℝ} (hT : 0 < T) :
    riemannSiegelThetaApprox T / Real.pi + 1 = riemannVonMangoldtMain T := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos hpi_pos
  have hexp_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  have hlog :
      Real.log (T / (2 * Real.pi * Real.exp 1)) = Real.log (T / (2 * Real.pi)) - 1 := by
    rw [show T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 by ring]
    rw [Real.log_div (ne_of_gt (div_pos hT h2pi_pos)) hexp_ne, Real.log_exp]
  unfold riemannSiegelThetaApprox riemannVonMangoldtMain
  rw [hlog]
  field_simp [hpi_ne]
  ring

/-- Theorem RH-11b (Strict Monotonicity of `riemannSiegelThetaApprox` on `[2π, ∞)`):
    For `2π ≤ t₁ < t₂`, `riemannSiegelThetaApprox t₁ < riemannSiegelThetaApprox t₂`. -/
theorem rh_11b_thetaApprox_strictMono_of_ge_two_pi {t₁ t₂ : ℝ}
    (ht₁ : 2 * Real.pi ≤ t₁) (hlt : t₁ < t₂) :
    riemannSiegelThetaApprox t₁ < riemannSiegelThetaApprox t₂ := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le h2pi_pos ht₁
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos hlt
  have hratio_ge1 : 1 ≤ t₁ / (2 * Real.pi) := (one_le_div h2pi_pos).mpr ht₁
  have hlog1_nonneg : 0 ≤ Real.log (t₁ / (2 * Real.pi)) := Real.log_nonneg hratio_ge1
  have hlog_step :
      1 - t₁ / t₂ < Real.log (t₂ / t₁) := by
    have hinv : Real.log (t₁ / t₂) < t₁ / t₂ - 1 := by
      have hne : t₁ / t₂ ≠ 1 := ne_of_lt ((div_lt_one ht₂_pos).mpr hlt)
      exact Real.log_lt_sub_one_of_pos (div_pos ht₁_pos ht₂_pos) hne
    have hneg : Real.log (t₂ / t₁) = -Real.log (t₁ / t₂) := by
      rw [← Real.log_inv, inv_div]
    linarith only [hinv, hneg]
  have hlog_diff :
      Real.log (t₂ / (2 * Real.pi)) = Real.log (t₁ / (2 * Real.pi)) + Real.log (t₂ / t₁) := by
    have hmul : t₂ / (2 * Real.pi) = (t₁ / (2 * Real.pi)) * (t₂ / t₁) := by
      field_simp [ne_of_gt ht₁_pos, ne_of_gt h2pi_pos]
      ring
    rw [hmul, Real.log_mul (ne_of_gt (div_pos ht₁_pos h2pi_pos)) (ne_of_gt (div_pos ht₂_pos ht₁_pos))]
  unfold riemannSiegelThetaApprox
  rw [hlog_diff]
  have h1 : t₂ - t₁ < t₂ * Real.log (t₂ / t₁) := by
    have hmul := mul_lt_mul_of_pos_left hlog_step ht₂_pos
    have hsimp : t₂ * (1 - t₁ / t₂) = t₂ - t₁ := by
      field_simp [ne_of_gt ht₂_pos]
    linarith only [hmul, hsimp]
  have h2 : 0 ≤ (t₂ - t₁) * Real.log (t₁ / (2 * Real.pi)) :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt hlt)) hlog1_nonneg
  linarith only [h1, h2]

/-- Theorem RH-11c (Uniqueness of Asymptotic Gram Points `g_n ≥ 2π`):
    For any integer `n`, at most one point `g ≥ 2π` satisfies `riemannSiegelThetaApprox g = n * π`. -/
theorem rh_11c_gram_point_unique (n : ℤ) {g₁ g₂ : ℝ}
    (hg₁ : 2 * Real.pi ≤ g₁) (hg₂ : 2 * Real.pi ≤ g₂)
    (h₁ : riemannSiegelThetaApprox g₁ = (n : ℝ) * Real.pi)
    (h₂ : riemannSiegelThetaApprox g₂ = (n : ℝ) * Real.pi) :
    g₁ = g₂ := by
  rcases lt_trichotomy g₁ g₂ with hlt | heq | hgt
  · exfalso
    have h := rh_11b_thetaApprox_strictMono_of_ge_two_pi hg₁ hlt
    linarith only [h, h₁, h₂]
  · exact heq
  · exfalso
    have h := rh_11b_thetaApprox_strictMono_of_ge_two_pi hg₂ hgt
    linarith only [h, h₁, h₂]

/-- Helper: 4-digit lower bound on `Real.log 2` for fast `linarith`. -/
private lemma log2_gt_d4 : (0.6931 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

/-- Helper: 4-digit upper bound on `Real.log 2` for fast `linarith`. -/
private lemma log2_lt_d4 : Real.log 2 < (0.6932 : ℝ) :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

/-- Helper: Elementary lower bound `1 - 1 / u ≤ Real.log u` for `0 < u`. -/
private lemma one_sub_inv_le_log {u : ℝ} (hu : 0 < u) : 1 - 1 / u ≤ Real.log u := by
  have h1 : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h1
  rw [one_div]
  linarith only [h1]

/-- Helper: `Real.log (4 * u) = 2 * Real.log 2 + Real.log u` for `0 < u`. -/
private lemma log_four_mul {u : ℝ} (hu : 0 < u) :
    Real.log (4 * u) = 2 * Real.log 2 + Real.log u := by
  have h4 : (4 : ℝ) * u = 2 * (2 * u) := by ring
  rw [h4, Real.log_mul (by norm_num) (ne_of_gt (mul_pos two_pos hu)),
    Real.log_mul (by norm_num) (ne_of_gt hu)]
  ring

/-- Theorem RH-11d (Certified Bracket for the First Gram Point `g₀ ∈ [17, 19]`):
    Given `3.1415 < π < 3.1416`, proves `riemannSiegelThetaApprox 17 < 0 < riemannSiegelThetaApprox 19`
    and hence existence and uniqueness of the asymptotic Gram point `g₀ ∈ [17, 19]`
    (`g₀ ≈ 17.8456`, satisfying `riemannSiegelThetaApprox g₀ = 0`). -/
theorem rh_11d_gram_point_g0_bracket
    (hpi_gt : (3.1415 : ℝ) < Real.pi) (hpi_lt : Real.pi < (3.1416 : ℝ)) :
    riemannSiegelThetaApprox 17 < 0 ∧
    0 < riemannSiegelThetaApprox 19 ∧
    ∃! g, g ∈ Set.Icc (17 : ℝ) 19 ∧ riemannSiegelThetaApprox g = 0 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := log2_gt_d4
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := log2_lt_d4
  have hth17 : riemannSiegelThetaApprox 17 < 0 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (17 : ℝ) / (2 * Real.pi) = 2 * (17 / (4 * Real.pi)) := by ring
    have hpos : 0 < (17 : ℝ) / (4 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((17 : ℝ) / (2 * Real.pi)) =
        Real.log 2 + Real.log (17 / (4 * Real.pi)) := by
      rw [hsplit, Real.log_mul (by norm_num) (ne_of_gt hpos)]
    have hlog_ub : Real.log (17 / (4 * Real.pi)) ≤ 17 / (4 * Real.pi) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 17 / (4 * Real.pi) < 17 / (4 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt]
  have hth19 : 0 < riemannSiegelThetaApprox 19 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (19 : ℝ) / (2 * Real.pi) = 4 * (19 / (8 * Real.pi)) := by ring
    have hpos : 0 < (19 : ℝ) / (8 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((19 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (19 / (8 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_lb : 1 - (8 * Real.pi) / 19 ≤ Real.log (19 / (8 * Real.pi)) := by
      have h := one_sub_inv_le_log hpos
      rw [one_div, inv_div] at h
      exact h
    rw [hlog_eq]
    linarith only [hlog2_gt, hlog_lb, hpi_lt]
  obtain ⟨g, hg, hzg⟩ := intermediate_value_Icc (by norm_num : (17 : ℝ) ≤ 19)
    (continuousOn_thetaApprox (by norm_num)) ⟨le_of_lt hth17, le_of_lt hth19⟩
  refine ⟨hth17, hth19, g, ⟨hg, hzg⟩, ?_⟩
  rintro g' ⟨hg', hzg'⟩
  exact rh_11c_gram_point_unique 0
    (by linarith only [hg'.1, hpi_lt]) (by linarith only [hg.1, hpi_lt])
    (by simpa using hzg') (by simpa using hzg)

/-- Theorem RH-11e (Certified Bracket for the Second Gram Point `g₁ ∈ [23, 24]`):
    Given `3.1415 < π < 3.1416`, proves `riemannSiegelThetaApprox 23 < π < riemannSiegelThetaApprox 24`
    and hence existence and uniqueness of the asymptotic Gram point `g₁ ∈ [23, 24]`
    (`g₁ ≈ 23.1703`, satisfying `riemannSiegelThetaApprox g₁ = π`). -/
theorem rh_11e_gram_point_g1_bracket
    (hpi_gt : (3.1415 : ℝ) < Real.pi) (hpi_lt : Real.pi < (3.1416 : ℝ)) :
    riemannSiegelThetaApprox 23 < Real.pi ∧
    Real.pi < riemannSiegelThetaApprox 24 ∧
    ∃! g, g ∈ Set.Icc (23 : ℝ) 24 ∧ riemannSiegelThetaApprox g = Real.pi := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := log2_gt_d4
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := log2_lt_d4
  have hth23 : riemannSiegelThetaApprox 23 < Real.pi := by
    unfold riemannSiegelThetaApprox
    have hsplit : (23 : ℝ) / (2 * Real.pi) = 4 * (23 / (8 * Real.pi)) := by ring
    have hpos : 0 < (23 : ℝ) / (8 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((23 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (23 / (8 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_ub : Real.log (23 / (8 * Real.pi)) ≤ 23 / (8 * Real.pi) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 23 / (8 * Real.pi) < 23 / (8 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt]
  have hth24 : Real.pi < riemannSiegelThetaApprox 24 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (24 : ℝ) / (2 * Real.pi) = 4 * (3 / Real.pi) := by ring
    have hpos : 0 < (3 : ℝ) / Real.pi := div_pos (by norm_num) hpi_pos
    have hlog_eq : Real.log ((24 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (3 / Real.pi) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_lb : 1 - Real.pi / 3 ≤ Real.log (3 / Real.pi) := by
      have h := one_sub_inv_le_log hpos
      rw [one_div, inv_div] at h
      exact h
    rw [hlog_eq]
    linarith only [hlog2_gt, hlog_lb, hpi_lt]
  obtain ⟨g, hg, hzg⟩ := intermediate_value_Icc (by norm_num : (23 : ℝ) ≤ 24)
    (continuousOn_thetaApprox (by norm_num)) ⟨le_of_lt hth23, le_of_lt hth24⟩
  refine ⟨hth23, hth24, g, ⟨hg, hzg⟩, ?_⟩
  rintro g' ⟨hg', hzg'⟩
  exact rh_11c_gram_point_unique 1
    (by linarith only [hg'.1, hpi_lt]) (by linarith only [hg.1, hpi_lt])
    (by simpa using hzg') (by simpa using hzg)

/- ============================================================================
   SECTION 2 (`RH-12`): CERTIFIED INTERVAL BRACKETING & SIGN CHANGES `γ₁, γ₂, γ₃`
   ============================================================================ -/

/-- Theorem RH-12a (Certified Interval-Arithmetic Sign-Change Zero Bracket):
    If `Z` is continuous on `[a, b]` and approximated by `Z_approx` with certified remainder
    bounds `|Z a - Z_approx a| ≤ err_a` and `|Z b - Z_approx b| ≤ err_b` such that the two
    error intervals lie strictly on opposite sides of `0`, then `Z a * Z b < 0` and `Z` has
    a certified zero `γ ∈ [a, b]`. -/
theorem rh_12a_certified_bracket_of_approx_and_error {Z Z_approx : ℝ → ℝ}
    {a b err_a err_b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Z (Set.Icc a b))
    (ha_err : |Z a - Z_approx a| ≤ err_a)
    (hb_err : |Z b - Z_approx b| ≤ err_b)
    (hsep : (Z_approx a + err_a < 0 ∧ 0 < Z_approx b - err_b) ∨
            (0 < Z_approx a - err_a ∧ Z_approx b + err_b < 0)) :
    Z a * Z b < 0 ∧ ∃ γ ∈ Set.Icc a b, Z γ = 0 := by
  have ha_lo := (abs_le.mp ha_err).1
  have ha_hi := (abs_le.mp ha_err).2
  have hb_lo := (abs_le.mp hb_err).1
  have hb_hi := (abs_le.mp hb_err).2
  rcases hsep with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
  · have hZa : Z a < 0 := by linarith only [ha_hi, hneg]
    have hZb : 0 < Z b := by linarith only [hb_lo, hpos]
    exact ⟨mul_neg_of_neg_of_pos hZa hZb,
      intermediate_value_Icc hab hcont ⟨le_of_lt hZa, le_of_lt hZb⟩⟩
  · have hZa : 0 < Z a := by linarith only [ha_lo, hpos]
    have hZb : Z b < 0 := by linarith only [hb_hi, hneg]
    exact ⟨mul_neg_of_pos_of_neg hZa hZb,
      intermediate_value_Icc' hab hcont ⟨le_of_lt hZb, le_of_lt hZa⟩⟩

/-- Theorem RH-12b (Riemann–Siegel `N = 1` Cutoff Regime `[2π, 8π)`):
    For `2π ≤ t < 8π` (covering the first three nontrivial zeros `γ₁ ≈ 14.13`, `γ₂ ≈ 21.02`,
    `γ₃ ≈ 25.01`), `1 ≤ √(t / (2π)) < 2`, so the Riemann–Siegel main sum has a single term
    `2 * cos (ϑ(t))`. -/
theorem rh_12b_rs_N1_cutoff {t : ℝ} (hlo : 2 * Real.pi ≤ t) (hhi : t < 8 * Real.pi) :
    1 ≤ Real.sqrt (t / (2 * Real.pi)) ∧ Real.sqrt (t / (2 * Real.pi)) < 2 := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  constructor
  · rw [Real.le_sqrt (by norm_num) (div_nonneg (le_trans (le_of_lt h2pi_pos) hlo) (le_of_lt h2pi_pos))]
    rw [one_pow, one_le_div h2pi_pos]
    exact hlo
  · rw [Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ h2pi_pos]
    linarith only [hhi]

/-- The `N = 1` Riemann–Siegel main sum `2 * cos(ϑ_approx(t))`. -/
noncomputable def riemannSiegelMainN1 (t : ℝ) : ℝ :=
  2 * Real.cos (riemannSiegelThetaApprox t)

/-- Helper: `riemannSiegelMainN1` is continuous on any closed positive interval `[a, b]`. -/
private lemma continuousOn_rsMainN1 {a b : ℝ} (ha : 0 < a) :
    ContinuousOn riemannSiegelMainN1 (Set.Icc a b) := by
  unfold riemannSiegelMainN1
  exact ContinuousOn.mul continuousOn_const
    (Real.continuous_cos.comp_continuousOn (continuousOn_thetaApprox ha))

/-- Theorem RH-12c (Certified Sign Change of `riemannSiegelMainN1` on `[14, 15]`):
    Given `3.1415 < π < 3.1416` (`Real.pi_gt_d4`, `Real.pi_lt_d4`) and Mathlib's `Real.log_two_gt_d9`
    / `Real.log_two_lt_d9`, proves:
    1. `riemannSiegelMainN1 14 < 0` (since `-π < ϑ_approx(14) < -π/2`),
    2. `0 < riemannSiegelMainN1 15` (since `-π/2 < ϑ_approx(15) < 0`),
    3. Hence there exists a certified root `γ₁_RS ∈ [14, 15]` (straddling `γ₁ ≈ 14.134725`). -/
theorem rh_12c_rs_N1_sign_change_on_14_15
    (hpi_gt : (3.1415 : ℝ) < Real.pi) (hpi_lt : Real.pi < (3.1416 : ℝ)) :
    riemannSiegelMainN1 14 < 0 ∧
    0 < riemannSiegelMainN1 15 ∧
    ∃ γ ∈ Set.Icc (14 : ℝ) 15, riemannSiegelMainN1 γ = 0 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := log2_gt_d4
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := log2_lt_d4
  have hth14_lt : riemannSiegelThetaApprox 14 < -Real.pi / 2 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (14 : ℝ) / (2 * Real.pi) = 2 * (7 / (2 * Real.pi)) := by ring
    have hpos : 0 < (7 : ℝ) / (2 * Real.pi) := div_pos (by norm_num) (mul_pos two_pos hpi_pos)
    have hlog_eq : Real.log ((14 : ℝ) / (2 * Real.pi)) =
        Real.log 2 + Real.log (7 / (2 * Real.pi)) := by
      rw [hsplit, Real.log_mul (by norm_num) (ne_of_gt hpos)]
    have hlog_ub : Real.log (7 / (2 * Real.pi)) ≤ 7 / (2 * Real.pi) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 7 / (2 * Real.pi) < 7 / (2 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt, hpi_lt]
  have hth14_gt : -Real.pi < riemannSiegelThetaApprox 14 := by
    unfold riemannSiegelThetaApprox
    have h2_le : (2 : ℝ) ≤ (14 : ℝ) / (2 * Real.pi) := by
      rw [le_div_iff₀ (mul_pos two_pos hpi_pos)]
      linarith only [hpi_lt]
    have hlog_lb : Real.log 2 ≤ Real.log ((14 : ℝ) / (2 * Real.pi)) :=
      Real.log_le_log (by norm_num) h2_le
    linarith only [hlog2_gt, hlog_lb, hpi_gt]
  have hth15_gt : -Real.pi / 2 < riemannSiegelThetaApprox 15 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (15 : ℝ) / (2 * Real.pi) = 2 * (15 / (4 * Real.pi)) := by ring
    have hpos : 0 < (15 : ℝ) / (4 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((15 : ℝ) / (2 * Real.pi)) =
        Real.log 2 + Real.log (15 / (4 * Real.pi)) := by
      rw [hsplit, Real.log_mul (by norm_num) (ne_of_gt hpos)]
    have hlog_lb : 1 - (4 * Real.pi) / 15 ≤ Real.log (15 / (4 * Real.pi)) := by
      have h := one_sub_inv_le_log hpos
      rw [one_div, inv_div] at h
      exact h
    rw [hlog_eq]
    linarith only [hlog2_gt, hlog_lb, hpi_gt, hpi_lt]
  have hth15_lt : riemannSiegelThetaApprox 15 < 0 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (15 : ℝ) / (2 * Real.pi) = 2 * (15 / (4 * Real.pi)) := by ring
    have hpos : 0 < (15 : ℝ) / (4 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((15 : ℝ) / (2 * Real.pi)) =
        Real.log 2 + Real.log (15 / (4 * Real.pi)) := by
      rw [hsplit, Real.log_mul (by norm_num) (ne_of_gt hpos)]
    have hlog_ub : Real.log (15 / (4 * Real.pi)) ≤ 15 / (4 * Real.pi) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 15 / (4 * Real.pi) < 15 / (4 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt]
  have hneg14 : riemannSiegelMainN1 14 < 0 := by
    unfold riemannSiegelMainN1
    have hcos_neg : Real.cos (riemannSiegelThetaApprox 14) < 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [hth14_lt]) (by linarith only [hth14_gt, hpi_pos])
    linarith only [hcos_neg]
  have hpos15 : 0 < riemannSiegelMainN1 15 := by
    unfold riemannSiegelMainN1
    have hcos_pos : 0 < Real.cos (riemannSiegelThetaApprox 15) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [hth15_gt], by linarith only [hth15_lt, hpi_pos]⟩
    linarith only [hcos_pos]
  exact ⟨hneg14, hpos15, intermediate_value_Icc (by norm_num)
    (continuousOn_rsMainN1 (by norm_num)) ⟨le_of_lt hneg14, le_of_lt hpos15⟩⟩

/-- Theorem RH-12d (Certified Sign Change of `riemannSiegelMainN1` on `[20, 22]`):
    Given `3.1415 < π < 3.1416`, proves:
    1. `0 < riemannSiegelMainN1 20` (since `0 < ϑ_approx(20) < π/2`),
    2. `riemannSiegelMainN1 22 < 0` (since `π/2 < ϑ_approx(22) < π`),
    3. Hence there exists a certified root `γ₂_RS ∈ [20, 22]` (straddling `γ₂ ≈ 21.022040`). -/
theorem rh_12d_rs_N1_sign_change_on_20_22
    (hpi_gt : (3.1415 : ℝ) < Real.pi) (hpi_lt : Real.pi < (3.1416 : ℝ)) :
    0 < riemannSiegelMainN1 20 ∧
    riemannSiegelMainN1 22 < 0 ∧
    ∃ γ ∈ Set.Icc (20 : ℝ) 22, riemannSiegelMainN1 γ = 0 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := log2_gt_d4
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := log2_lt_d4
  have hth20_gt : 0 < riemannSiegelThetaApprox 20 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (20 : ℝ) / (2 * Real.pi) = 4 * (5 / (2 * Real.pi)) := by ring
    have hpos : 0 < (5 : ℝ) / (2 * Real.pi) := div_pos (by norm_num) (mul_pos two_pos hpi_pos)
    have hlog_eq : Real.log ((20 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (5 / (2 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_lb : 1 - (2 * Real.pi) / 5 ≤ Real.log (5 / (2 * Real.pi)) := by
      have h := one_sub_inv_le_log hpos
      rw [one_div, inv_div] at h
      exact h
    rw [hlog_eq]
    linarith only [hlog2_gt, hlog_lb, hpi_lt]
  have hth20_lt : riemannSiegelThetaApprox 20 < Real.pi / 2 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (20 : ℝ) / (2 * Real.pi) = 4 * (5 / (2 * Real.pi)) := by ring
    have hpos : 0 < (5 : ℝ) / (2 * Real.pi) := div_pos (by norm_num) (mul_pos two_pos hpi_pos)
    have hlog_eq : Real.log ((20 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (5 / (2 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_ub : Real.log (5 / (2 * Real.pi)) ≤ 5 / (2 * Real.pi) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 5 / (2 * Real.pi) < 5 / (2 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt]
  have hth22_gt : Real.pi / 2 < riemannSiegelThetaApprox 22 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (22 : ℝ) / (2 * Real.pi) = 4 * (11 / (4 * Real.pi)) := by ring
    have hpos : 0 < (11 : ℝ) / (4 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((22 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (11 / (4 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_lb : 1 - (4 * Real.pi) / 11 ≤ Real.log (11 / (4 * Real.pi)) := by
      have h := one_sub_inv_le_log hpos
      rw [one_div, inv_div] at h
      exact h
    rw [hlog_eq]
    linarith only [hlog2_gt, hlog_lb, hpi_lt]
  have hth22_lt : riemannSiegelThetaApprox 22 < Real.pi := by
    unfold riemannSiegelThetaApprox
    have hsplit : (22 : ℝ) / (2 * Real.pi) = 4 * (11 / (4 * Real.pi)) := by ring
    have hpos : 0 < (11 : ℝ) / (4 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((22 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (11 / (4 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_ub : Real.log (11 / (4 * Real.pi)) ≤ 11 / (4 * Real.pi) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 11 / (4 * Real.pi) < 11 / (4 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt]
  have hpos20 : 0 < riemannSiegelMainN1 20 := by
    unfold riemannSiegelMainN1
    have hcos_pos : 0 < Real.cos (riemannSiegelThetaApprox 20) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [hth20_gt, hpi_pos], hth20_lt⟩
    linarith only [hcos_pos]
  have hneg22 : riemannSiegelMainN1 22 < 0 := by
    unfold riemannSiegelMainN1
    have hcos_neg : Real.cos (riemannSiegelThetaApprox 22) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hth22_gt (by linarith only [hth22_lt, hpi_pos])
    linarith only [hcos_neg]
  exact ⟨hpos20, hneg22, intermediate_value_Icc' (by norm_num)
    (continuousOn_rsMainN1 (by norm_num)) ⟨le_of_lt hneg22, le_of_lt hpos20⟩⟩

/-- Theorem RH-12e (Certified Sign Change of `riemannSiegelMainN1` on `[24, 26]`):
    Given `3.1415 < π < 3.1416`, proves:
    1. `riemannSiegelMainN1 24 < 0` (since `π < ϑ_approx(24) < 3π/2`),
    2. `0 < riemannSiegelMainN1 26` (since `3π/2 < ϑ_approx(26) < 2π`),
    3. Hence there exists a certified root `γ₃_RS ∈ [24, 26]`.
    (Note: `8π ≈ 25.1327` lies inside `[24, 26]`, so this certifies the sign change of the
    `N = 1` asymptotic main sum `2 * cos(ϑ_approx(t))` near `25.49`, while the true third zero
    of `ζ(1/2 + it)` is shifted to `γ₃ ≈ 25.010858` by the Riemann–Siegel remainder.) -/
theorem rh_12e_rs_N1_sign_change_on_24_26
    (hpi_gt : (3.1415 : ℝ) < Real.pi) (hpi_lt : Real.pi < (3.1416 : ℝ)) :
    riemannSiegelMainN1 24 < 0 ∧
    0 < riemannSiegelMainN1 26 ∧
    ∃ γ ∈ Set.Icc (24 : ℝ) 26, riemannSiegelMainN1 γ = 0 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := log2_gt_d4
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := log2_lt_d4
  have hth24_gt : Real.pi < riemannSiegelThetaApprox 24 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (24 : ℝ) / (2 * Real.pi) = 4 * (3 / Real.pi) := by ring
    have hpos : 0 < (3 : ℝ) / Real.pi := div_pos (by norm_num) hpi_pos
    have hlog_eq : Real.log ((24 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (3 / Real.pi) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_lb : 1 - Real.pi / 3 ≤ Real.log (3 / Real.pi) := by
      have h := one_sub_inv_le_log hpos
      rw [one_div, inv_div] at h
      exact h
    rw [hlog_eq]
    linarith only [hlog2_gt, hlog_lb, hpi_lt]
  have hth24_lt : riemannSiegelThetaApprox 24 < 3 * Real.pi / 2 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (24 : ℝ) / (2 * Real.pi) = 4 * (3 / Real.pi) := by ring
    have hpos : 0 < (3 : ℝ) / Real.pi := div_pos (by norm_num) hpi_pos
    have hlog_eq : Real.log ((24 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (3 / Real.pi) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_ub : Real.log (3 / Real.pi) ≤ 3 / Real.pi - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 3 / Real.pi < 3 / (3.1415 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt]
  have hth26_gt : 3 * Real.pi / 2 < riemannSiegelThetaApprox 26 := by
    unfold riemannSiegelThetaApprox
    have hsplit : (26 : ℝ) / (2 * Real.pi) = 4 * (13 / (4 * Real.pi)) := by ring
    have hpos : 0 < (13 : ℝ) / (4 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((26 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (13 / (4 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_lb : 1 - (4 * Real.pi) / 13 ≤ Real.log (13 / (4 * Real.pi)) := by
      have h := one_sub_inv_le_log hpos
      rw [one_div, inv_div] at h
      exact h
    rw [hlog_eq]
    linarith only [hlog2_gt, hlog_lb, hpi_lt]
  have hth26_lt : riemannSiegelThetaApprox 26 < 2 * Real.pi := by
    unfold riemannSiegelThetaApprox
    have hsplit : (26 : ℝ) / (2 * Real.pi) = 4 * (13 / (4 * Real.pi)) := by ring
    have hpos : 0 < (13 : ℝ) / (4 * Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) hpi_pos)
    have hlog_eq : Real.log ((26 : ℝ) / (2 * Real.pi)) =
        2 * Real.log 2 + Real.log (13 / (4 * Real.pi)) := by
      rw [hsplit, log_four_mul hpos]
    have hlog_ub : Real.log (13 / (4 * Real.pi)) ≤ 13 / (4 * Real.pi) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have hdiv_ub : 13 / (4 * Real.pi) < 13 / (4 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [hpi_gt])
    rw [hlog_eq]
    linarith only [hlog2_lt, hlog_ub, hdiv_ub, hpi_gt]
  have hneg24 : riemannSiegelMainN1 24 < 0 := by
    unfold riemannSiegelMainN1
    have hcos_neg : Real.cos (riemannSiegelThetaApprox 24) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [hth24_gt, hpi_pos]) (by linarith only [hth24_lt])
    linarith only [hcos_neg]
  have hpos26 : 0 < riemannSiegelMainN1 26 := by
    unfold riemannSiegelMainN1
    have hcos_pos : 0 < Real.cos (riemannSiegelThetaApprox 26) := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hth26_gt], by linarith only [hth26_lt, hpi_pos]⟩
    linarith only [hcos_pos]
  exact ⟨hneg24, hpos26, intermediate_value_Icc (by norm_num)
    (continuousOn_rsMainN1 (by norm_num)) ⟨le_of_lt hneg24, le_of_lt hpos26⟩⟩

end ZetaZeroBrackets
