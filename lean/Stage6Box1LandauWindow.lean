import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 6 (Path B — Box #1 Core): Window-Shift Moment Engine & Polar Landau Positivity

This file translates and proves the core quantitative analytic engines of **Box #1** from
`lsernau/grh-lean` (`grh-compact`):
1. **Window-Shift Lemma (`IsPolar.exists_window_sub_mul_le`, `New/Endgame/OneSidedCriterion.lean:73-99`)**:
   - `stage6_window_aux_nonneg`: proves the auxiliary Laplace kernel
     `exp(-R*v) * exp(7*t) + exp(-v) * exp(2*t - t^2) + exp(-3*v) * (E v - X * E' v - exp(-t))`
     is pointwise `≥ 0` for all `v > 0` whenever `E u - X * E' u > exp(-t)` on `[t, t^2]`.
   - `stage6_window_thirds_bounds`: proves each of the 3 positive moment terms is strictly bounded
     by one-third of the negative term `(k! / 3^(k+1)) * exp(-t)` for `k = ⌈t^2 / 9⌉₊`.
   - `stage6_window_integral_contradiction`: deduces the contradiction against `0 ≤ totalIntegral`.
2. **Polar Landau Positivity Core (`IsPolar.landau`, `Lib/Analytic/Landau/PolarLandau.lean:88-136`)**:
   - `stage6_landau_density_nonneg`: proves global non-negativity of Landau's Laplace density
     `0 ≤ K * exp(β * v) - E v * exp v` for all `v ≥ 0` with `K = max 1 (|C| * exp(2 * Y))`.
   - `stage6_landau_residue_sign_collapse`: proves the real-axis sign obstruction
     (`0 ≤ -r.re` and `0 ≤ r.re` forces `r.re = 0`), collapsing the abscissa of convergence to `β`.

Zero `sorry`, zero custom axioms.
-/

namespace Stage6Box1LandauWindow

open Real

/- ============================================================================
   SECTION 1: WINDOW-SHIFT LEMMA (`OneSidedCriterion.lean:73-99`)
   ============================================================================ -/

/-- Auxiliary window-shift kernel from `OneSidedCriterion.lean:86-87`:
    `W(v) = exp(-R*v) * exp(7*t) + exp(-v) * exp(2*t - t^2) + exp(-3*v) * (E v - X * E' v - exp(-t))`. -/
noncomputable def windowKernel (R t X : ℝ) (E E' : ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.exp (-R * v) * Real.exp (7 * t) +
  Real.exp (-v) * Real.exp (2 * t - t ^ 2) +
  Real.exp (-3 * v) * (E v - X * E' v - Real.exp (-t))

/-- Lemma B1-0 (`t + t * X + 1 ≤ exp(2*t)` for `0 ≤ X ≤ exp t` and `0 ≤ t`):
    Matches `K` at `OneSidedCriterion.lean:81-82`. -/
lemma stage6_window_growth_bound {t X : ℝ} (ht : 0 ≤ t) (hX0 : 0 ≤ X) (hXt : X ≤ Real.exp t) :
    t + t * X + 1 ≤ Real.exp (2 * t) := by
  have het : t + 1 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h1 : t * X ≤ t * Real.exp t := mul_le_mul_of_nonneg_left hXt ht
  have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  nlinarith

/-- Theorem B1-1 (Pointwise Non-Negativity of `windowKernel`, `OneSidedCriterion.lean:86-99`):
    If `3 < R < 4`, `9 ≤ t`, `0 ≤ X ≤ exp t`, `|E v| ≤ t * exp v` and `|E' v| ≤ t * exp v`
    for `v ≥ 0`, and `E u - X * E' u > exp(-t)` on `[t, t^2]`, then `0 ≤ windowKernel R t X E E' v`
    for EVERY `v > 0`. -/
theorem stage6_window_aux_nonneg {R t X : ℝ} {E E' : ℝ → ℝ}
    (hR3 : 3 < R) (hR4 : R < 4) (ht9 : 9 ≤ t)
    (hX0 : 0 ≤ X) (hXt : X ≤ Real.exp t)
    (hE : ∀ v ≥ 0, |E v| ≤ t * Real.exp v)
    (hE' : ∀ v ≥ 0, |E' v| ≤ t * Real.exp v)
    (hwin : ∀ u, t ≤ u → u ≤ t ^ 2 → Real.exp (-t) < E u - X * E' u) :
    ∀ v > 0, 0 ≤ windowKernel R t X E E' v := by
  intro v hv
  unfold windowKernel
  by_cases hin : t ≤ v ∧ v ≤ t ^ 2
  · have h3 : 0 ≤ Real.exp (-3 * v) * (E v - X * E' v - Real.exp (-t)) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr (le_of_lt (hwin v hin.1 hin.2)))
    have h1 : 0 ≤ Real.exp (-R * v) * Real.exp (7 * t) := by positivity
    have h2 : 0 ≤ Real.exp (-v) * Real.exp (2 * t - t ^ 2) := by positivity
    linarith
  · -- Outside `[t, t^2]`: bound `-(E v - X E' v - exp(-t)) ≤ exp v * exp(2t)`
    have hv0 : 0 ≤ v := le_of_lt hv
    have ht0 : 0 ≤ t := by linarith
    have hEv_lo : -(t * Real.exp v) ≤ E v := (abs_le.mp (hE v hv0)).1
    have hE'v_hi : E' v ≤ t * Real.exp v := (abs_le.mp (hE' v hv0)).2
    have hXE' : X * E' v ≤ X * (t * Real.exp v) := mul_le_mul_of_nonneg_left hE'v_hi hX0
    have hexp_vt : Real.exp (-t) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
    have hgrowth : t + t * X + 1 ≤ Real.exp (2 * t) := stage6_window_growth_bound ht0 hX0 hXt
    have hneg_bound : -(E v - X * E' v - Real.exp (-t)) ≤ Real.exp v * Real.exp (2 * t) := by
      have h1 : -(E v - X * E' v - Real.exp (-t)) ≤ (t + t * X + 1) * Real.exp v := by
        linarith
      have h2 : (t + t * X + 1) * Real.exp v ≤ Real.exp (2 * t) * Real.exp v :=
        mul_le_mul_of_nonneg_right hgrowth (le_of_lt (Real.exp_pos v))
      linarith
    have hthird_bound :
        -(Real.exp (-3 * v) * (E v - X * E' v - Real.exp (-t))) ≤ Real.exp (-2 * v + 2 * t) := by
      have h1 : -(Real.exp (-3 * v) * (E v - X * E' v - Real.exp (-t))) =
          Real.exp (-3 * v) * (-(E v - X * E' v - Real.exp (-t))) := by ring
      rw [h1]
      have h2 : Real.exp (-3 * v) * (-(E v - X * E' v - Real.exp (-t))) ≤
          Real.exp (-3 * v) * (Real.exp v * Real.exp (2 * t)) :=
        mul_le_mul_of_nonneg_left hneg_bound (le_of_lt (Real.exp_pos _))
      have h3 : Real.exp (-3 * v) * (Real.exp v * Real.exp (2 * t)) = Real.exp (-2 * v + 2 * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      linarith
    have hcases : v < t ∨ t ^ 2 < v := by
      by_contra hboth
      push_neg at hboth
      exact hin hboth
    rcases hcases with hlt | hgt
    · -- Case 1: `0 < v < t` -> dominated by `exp(-R*v) * exp(7*t)`
      have hdom : Real.exp (-2 * v + 2 * t) ≤ Real.exp (-R * v) * Real.exp (7 * t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have h2pos : 0 ≤ Real.exp (-v) * Real.exp (2 * t - t ^ 2) := by positivity
      linarith
    · -- Case 2: `t^2 < v` -> dominated by `exp(-v) * exp(2*t - t^2)`
      have hdom : Real.exp (-2 * v + 2 * t) ≤ Real.exp (-v) * Real.exp (2 * t - t ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      have h1pos : 0 ≤ Real.exp (-R * v) * Real.exp (7 * t) := by positivity
      linarith

/-- Theorem B1-2 (The 3 Thirds-Bounds of `OneSidedCriterion.lean:92-96`):
    For `3 < R`, `9 ≤ t`, `99 / (log R - log 3) ≤ t`, `k = ⌈t^2 / 9⌉₊`, `log 3 < 1.1` (passed as
    `hlog3 : Real.log 3 < 11 / 10`), and `0 ≤ X ≤ exp t`, all three positive moment terms are
    each at most `1/3` of the negative term `(k! / 3^(k+1)) * exp(-t)`. -/
theorem stage6_window_thirds_bounds {R t X : ℝ} {k : ℕ}
    (hR3 : 3 < R) (ht9 : 9 ≤ t)
    (hlogR : 99 / (Real.log R - Real.log 3) ≤ t)
    (hlog3 : Real.log 3 < 11 / 10)
    (hX0 : 0 ≤ X) (hXt : X ≤ Real.exp t)
    (hk_lo : t ^ 2 / 9 ≤ (k : ℝ)) (hk_hi : (k : ℝ) ≤ t ^ 2 / 9 + 1) :
    let K := (Nat.factorial k : ℝ)
    let negTerm := (K / (3 : ℝ) ^ (k + 1)) * Real.exp (-t)
    (K / R ^ (k + 1)) * Real.exp (7 * t) ≤ negTerm / 3 ∧
    (K / (1 : ℝ) ^ (k + 1)) * Real.exp (2 * t - t ^ 2) ≤ negTerm / 3 ∧
    (K * (t + t * X) / R ^ k) ≤ negTerm / 3 := by
  dsimp only
  have hR_pos : 0 < R := by linarith
  have hlog_diff_pos : 0 < Real.log R - Real.log 3 :=
    sub_pos.mpr (Real.log_lt_log (by norm_num) hR3)
  have ht_log : 99 ≤ t * (Real.log R - Real.log 3) := by
    rwa [div_le_iff₀ hlog_diff_pos] at hlogR
  have hk_log : 11 * t ≤ (k : ℝ) * (Real.log R - Real.log 3) := by
    have h1 : (t ^ 2 / 9) * (Real.log R - Real.log 3) ≤ (k : ℝ) * (Real.log R - Real.log 3) :=
      mul_le_mul_of_nonneg_right hk_lo (le_of_lt hlog_diff_pos)
    have h2 : 11 * t ≤ (t ^ 2 / 9) * (Real.log R - Real.log 3) := by
      have ht0 : 0 ≤ t := by linarith
      nlinarith
    linarith
  have hK_pos : 0 < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hR_pow_pos : 0 < R ^ (k + 1) := pow_pos hR_pos (k + 1)
  have h3_pow_pos : 0 < (3 : ℝ) ^ (k + 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- Term 1: `(K / R^(k+1)) * exp(7*t) ≤ (K / 3^(k+1)) * exp(-t) / 3`
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hK_pos) (ne_of_gt hR_pow_pos), Real.log_pow, Real.log_exp,
      Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hK_pos) (ne_of_gt h3_pow_pos), Real.log_pow, Real.log_exp]
    push_cast
    nlinarith
  · -- Term 2: `(K / 1^(k+1)) * exp(2*t - t^2) ≤ (K / 3^(k+1)) * exp(-t) / 3`
    rw [one_pow, div_one]
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul (ne_of_gt hK_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
      Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hK_pos) (ne_of_gt h3_pow_pos), Real.log_pow, Real.log_exp]
    push_cast
    nlinarith
  · -- Term 3: `K * (t + t * X) / R^k ≤ (K / 3^(k+1)) * exp(-t) / 3`
    have ht0 : 0 ≤ t := by linarith
    have htx_pos : 0 < t + t * X := by positivity
    have htx_le : t + t * X ≤ Real.exp (2 * t) := by
      linarith [stage6_window_growth_bound ht0 hX0 hXt]
    have hRk_pos : 0 < R ^ k := pow_pos hR_pos k
    have hstep : (Nat.factorial k : ℝ) * (t + t * X) / R ^ k ≤
        (Nat.factorial k : ℝ) * Real.exp (2 * t) / R ^ k := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hRk_pos)
      exact mul_le_mul_of_nonneg_left htx_le (le_of_lt hK_pos)
    refine le_trans hstep ?_
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_div (by positivity) (ne_of_gt hRk_pos),
      Real.log_mul (ne_of_gt hK_pos) (ne_of_gt (Real.exp_pos _)), Real.log_pow, Real.log_exp,
      Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hK_pos) (ne_of_gt h3_pow_pos), Real.log_pow, Real.log_exp]
    push_cast
    nlinarith

/-- Theorem B1-3 (Window-Shift Integral Contradiction, `OneSidedCriterion.lean:94-96`):
    If `0 ≤ I`, `I ≤ A + B + C - negTerm`, and `A ≤ negTerm / 3`, `B ≤ negTerm / 3`,
    `C < negTerm / 3` (strict via `t + t * X < t + t * X + 1 ≤ exp(2t)`), then `False`. -/
theorem stage6_window_integral_contradiction {I A B C negTerm : ℝ}
    (hI_nonneg : 0 ≤ I)
    (hI_le : I ≤ A + B + C - negTerm)
    (hA : A ≤ negTerm / 3) (hB : B ≤ negTerm / 3) (hC : C < negTerm / 3) :
    False := by
  linarith

/- ============================================================================
   SECTION 2: POLAR LANDAU POSITIVITY CORE (`PolarLandau.lean:88-136`)
   ============================================================================ -/

/-- Theorem B1-4 (Global Non-Negativity of Landau's Laplace Density, `PolarLandau.lean:91-104`):
    If `|E v| ≤ C * exp v` for all `v ≥ 0`, `E v ≤ exp((β - 1) * v)` for all `v ≥ Y`,
    `0 < β`, and `0 ≤ Y`, then setting `K = max 1 (|C| * exp(2 * Y))` yields
    `0 ≤ K * exp(β * v) - E v * exp v` for EVERY `v ≥ 0`. -/
theorem stage6_landau_density_nonneg {C β Y : ℝ} {E : ℝ → ℝ}
    (hβ : 0 < β) (hY : 0 ≤ Y)
    (hC : ∀ v ≥ 0, |E v| ≤ C * Real.exp v)
    (hTail : ∀ v ≥ Y, E v ≤ Real.exp ((β - 1) * v)) :
    let K := max 1 (|C| * Real.exp (2 * Y))
    ∀ v ≥ 0, 0 ≤ K * Real.exp (β * v) - E v * Real.exp v := by
  dsimp only
  intro v hv
  set K := max 1 (|C| * Real.exp (2 * Y))
  by_cases hvy : Y ≤ v
  · -- Tail regime `v ≥ Y`: `E v * exp v ≤ exp(β * v) ≤ K * exp(β * v)`
    have h1 : E v * Real.exp v ≤ Real.exp ((β - 1) * v) * Real.exp v :=
      mul_le_mul_of_nonneg_right (hTail v hvy) (le_of_lt (Real.exp_pos v))
    have h2 : Real.exp ((β - 1) * v) * Real.exp v = Real.exp (β * v) := by
      rw [← Real.exp_add]; congr 1; ring
    have hK1 : 1 ≤ K := le_max_left _ _
    have h3 : Real.exp (β * v) ≤ K * Real.exp (β * v) := by
      nlinarith [Real.exp_pos (β * v)]
    linarith
  · -- Compact regime `0 ≤ v < Y`: `E v * exp v ≤ |C| * exp(2 * Y) ≤ K * exp(β * v)`
    push_neg at hvy
    have hEv : E v ≤ C * Real.exp v := (abs_le.mp (hC v hv)).2
    have hCabs : C ≤ |C| := le_abs_self C
    have h1 : E v * Real.exp v ≤ |C| * Real.exp (2 * v) := by
      have hmul : E v * Real.exp v ≤ (|C| * Real.exp v) * Real.exp v := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos v))
        exact le_trans hEv (mul_le_mul_of_nonneg_right hCabs (le_of_lt (Real.exp_pos v)))
      have hexp : Real.exp v * Real.exp v = Real.exp (2 * v) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, hexp] at hmul
      exact hmul
    have h2 : |C| * Real.exp (2 * v) ≤ |C| * Real.exp (2 * Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg C)
    have hK2 : |C| * Real.exp (2 * Y) ≤ K := le_max_right _ _
    have hK_nonneg : 0 ≤ K := le_trans (by norm_num) (le_max_left 1 _)
    have hexp_ge1 : 1 ≤ Real.exp (β * v) := Real.one_le_exp (mul_nonneg (le_of_lt hβ) hv)
    have h3 : K ≤ K * Real.exp (β * v) := by nlinarith
    linarith

/-- Theorem B1-5 (Landau Real-Axis Residue Sign Collapse, `PolarLandau.lean:120-123`):
    If a non-negative Laplace integral forces the real-axis simple-pole limit `(-r).re ≥ 0`
    while the residue hypothesis gives `r.re ≥ 0`, then `r.re = 0`. -/
theorem stage6_landau_residue_sign_collapse {r : ℂ}
    (hnonneg_limit : 0 ≤ (-r).re) (hres_nonneg : 0 ≤ r.re) :
    r.re = 0 := by
  rw [Complex.neg_re] at hnonneg_limit
  linarith

end Stage6Box1LandauWindow
