import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 2: Simplified & Translated Endgame Covolume Squeeze (`star_inequality`)

This file translates and simplifies the **Endgame Covolume Squeeze** of `lsernau/grh-lean`
(`grh-compact/src/New/Main.lean`, `New/Endgame/ShortAndEnough.lean`, and
`New/Endgame/LongForms.lean`) into clean, fast-compiling Lean 4.15.0 + Mathlib.

It captures the exact algebraic spine:
1. `stage2_heightPerRow_le`: Level-prime excess cancellation (`m * a * (w + G)` cancels identically).
2. `stage2_integral_forms_long_core`: Product-formula lower bound (`Theorem C`) from `HeightLe.nonneg`.
3. `stage2_star_inequality`: Two-sided covolume squeeze (`Theorems A + B + C → m * rem ≤ (log b)² * 𝓑`).
4. `stage2_primeError_bound_of_star_and_window`: Window shift + square-root saving (`1/m`).

Zero `sorry`, zero custom axioms.
-/

namespace Stage2EndgameSqueeze

open Real

/- ============================================================================
   SECTION 1: MINIMAL AXIOMATIC INTERFACE FOR THEOREMS A, B, AND C
   Translated from `New/Main.lean` (L27-145) & `New/Endgame/LongForms.lean`
   ============================================================================ -/

/-- Minimal axiomatic interface encapsulating the outputs of Theorems A (`short_forms`),
    B (`enough_forms`), and C (`integral_forms_long`) along with the scale parameters of
    admissible data `D : Data P` in `grh-compact`. -/
structure CovolumeSqueezeData where
  /-- Dimension `d = finrank ℂ D.rows > 0` of the target cusp-form space. -/
  rowDim : ℝ
  rowDim_pos : 0 < rowDim
  /-- Number `n ≤ d` of linearly independent rows in the family from Theorems A & B. -/
  n : ℝ
  n_le_rowDim : n ≤ rowDim
  /-- Number of theta lifts `m ∈ [√x, 2√x]`. -/
  m : ℝ
  m_pos : 0 < m
  /-- Scale `b > 1` with `logB = log b > 0` and error budget `budget = f * a * (log b)³ > 0`. -/
  b : ℝ
  b_pos : 0 < b
  logB : ℝ
  logB_pos : 0 < logB
  budget : ℝ
  budget_pos : 0 < budget
  /-- Primary scale `x > 0`. -/
  x : ℝ
  x_pos : 0 < x
  /-- Main height `h_main = m * k * U` (cancels between upper and lower covolume bounds). -/
  mainHeight : ℝ
  /-- Prime-sum remainder `rem = Data.remainder`. -/
  remainder : ℝ
  /-- Upper bound `V` on `log (covolumeSq)` and `δ` on log-index `IndexLe`. -/
  V : ℝ
  δ : ℝ
  /-- Theorem A (short forms — covolume bound): `V ≤ n * (h_main - m * rem + L)` with `L = logB * budget`. -/
  thmA_covolume : V ≤ n * (mainHeight - m * remainder + logB * budget)
  /-- Theorem A + B (index bound): `δ ≤ 5 * d * log(1 + b²) * budget`. -/
  thmAB_index : δ ≤ 5 * rowDim * Real.log (1 + b ^ 2) * budget
  /-- Theorem B (enough forms — spanning deficit): `(1 - 4 / b²) * d ≤ n`. -/
  thmB_spanning : (1 - 4 / b ^ 2) * rowDim ≤ n
  /-- Theorem C (integral forms are long — lower bound): `d * (h_main - 3 * L) ≤ V + 2 * δ`. -/
  thmC_long : rowDim * (mainHeight - 3 * (logB * budget)) ≤ V + 2 * δ
  /-- Crude bound (`abs_mainHeight_add_remainder_le`): `|h_main| + m * |rem| ≤ b² * x⁹⁹`. -/
  crude_bound : |mainHeight| + m * |remainder| ≤ b ^ 2 * x ^ 99
  /-- Scale dominance (`HasLogBound`): all error terms sum to at most `(log b)² * budget`. -/
  scale_dominance :
    4 * (logB * budget) + 4 * x ^ 99 + 10 * Real.log (1 + b ^ 2) * budget ≤ logB ^ 2 * budget

/- ============================================================================
   SECTION 2: LEVEL-PRIME EXCESS CANCELLATION (`Data.heightPerRow_le`)
   Translated from `New/Endgame/ShortAndEnough.lean` (L48-70)
   ============================================================================ -/

/-- Theorem S2-1 (`Data.heightPerRow_le` algebraic cancellation):
    When the level prime `N` is chosen with `m * (w + G) - (G + (15/2) * logB) ≤ logN`,
    the dominant excess term `m * a * (w + G)` cancels identically between the `m` lifts
    and `-a * logN`, bounding `heightPerRow` by `mainHeight - m * remainder` plus lower-order
    error terms. -/
theorem stage2_heightPerRow_le
    {heightPerRow mainHeight m remainder tops jetSize mainAsk a logN w G logA logB : ℝ}
    (htops : 0 ≤ tops) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdef : heightPerRow = mainHeight - m * remainder + tops * (m * (jetSize - mainAsk) - a * logN))
    (hexcess : jetSize - mainAsk ≤ a * (w + G) + (1 + logA / 2))
    (hlevel : m * (w + G) - (G + 15 / 2 * logB) ≤ logN) :
    heightPerRow ≤
      mainHeight - m * remainder + tops * (m * (1 + logA / 2) + a * (G + 15 / 2 * logB)) := by
  have h1 : m * (jetSize - mainAsk) ≤ m * (a * (w + G) + (1 + logA / 2)) :=
    mul_le_mul_of_nonneg_left hexcess hm
  have h2 : a * (m * (w + G) - (G + 15 / 2 * logB)) ≤ a * logN :=
    mul_le_mul_of_nonneg_left hlevel ha
  have hinner : m * (jetSize - mainAsk) - a * logN ≤
      m * (1 + logA / 2) + a * (G + 15 / 2 * logB) := by
    linarith
  have hmul : tops * (m * (jetSize - mainAsk) - a * logN) ≤
      tops * (m * (1 + logA / 2) + a * (G + 15 / 2 * logB)) :=
    mul_le_mul_of_nonneg_left hinner htops
  linarith

/- ============================================================================
   SECTION 3: PRODUCT-FORMULA LOWER BOUND (`Data.integral_forms_long` — Theorem C)
   Translated from `New/Endgame/LongForms.lean` (L63-71)
   ============================================================================ -/

/-- Theorem S2-2 (`Data.integral_forms_long` core):
    Combining the product-formula non-negativity of the height of
    `(𝔷(θ)/𝔷(1))² * (𝔷(1)²/𝔷(θ)²) = 1` (`0 ≤ 2 * (V + 2δ + d*b) + 2 * d * (2L - h_main)`)
    with the scale inequality `b ≤ L` yields Theorem C: `d * (h_main - 3L) ≤ V + 2δ`. -/
theorem stage2_integral_forms_long_core
    {d mainHeight L V δ b : ℝ} (hd : 0 ≤ d)
    (hprod : 0 ≤ 2 * (V + 2 * δ + d * b) + 2 * d * (2 * L - mainHeight))
    (hbL : b ≤ L) :
    d * (mainHeight - 3 * L) ≤ V + 2 * δ := by
  have hdb : d * b ≤ d * L := mul_le_mul_of_nonneg_left hbL hd
  linarith

/- ============================================================================
   SECTION 4: THE MAIN INEQUALITY (⋆) (`star_inequality`)
   Translated from `New/Main.lean` (L121-145)
   ============================================================================ -/

/-- Lemma S2-3 (Crude lower bound on `h = h_main - m * rem + L`):
    `-h ≤ b² * x⁹⁹`. -/
theorem stage2_crude_neg_h_bound (D : CovolumeSqueezeData) :
    -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) ≤ D.b ^ 2 * D.x ^ 99 := by
  have hL : 0 < D.logB * D.budget := mul_pos D.logB_pos D.budget_pos
  have h1 : -D.mainHeight ≤ |D.mainHeight| := neg_le_abs D.mainHeight
  have h2 : D.remainder ≤ |D.remainder| := le_abs_self D.remainder
  have h3 : D.m * D.remainder ≤ D.m * |D.remainder| :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt D.m_pos)
  linarith [D.crude_bound]

/-- Theorem S2-4 (Two-Sided Covolume Squeeze before dividing by `rowDim`):
    Combines Theorems A, B, and C so that `b²` cancels in the missing-dimension penalty
    `(d - n) * (-h) ≤ (4 / b²) * d * (b² * x⁹⁹) = 4 * d * x⁹⁹`. -/
theorem stage2_covolume_squeeze_before_div (D : CovolumeSqueezeData) :
    D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      D.rowDim * (D.mainHeight - D.m * D.remainder + D.logB * D.budget +
        4 * D.x ^ 99 + 10 * Real.log (1 + D.b ^ 2) * D.budget) := by
  set d := D.rowDim
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L
  have hcrude : -h ≤ D.b ^ 2 * D.x ^ 99 := stage2_crude_neg_h_bound D
  have hdn_nonneg : 0 ≤ d - D.n := sub_nonneg.mpr D.n_le_rowDim
  have hdn_le : d - D.n ≤ (4 / D.b ^ 2) * d := by
    have hsp := D.thmB_spanning
    linarith
  have hb2_ne : D.b ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt D.b_pos)
  have hbx_nonneg : 0 ≤ D.b ^ 2 * D.x ^ 99 :=
    mul_nonneg (sq_nonneg D.b) (pow_nonneg (le_of_lt D.x_pos) 99)
  have hmiss1 : (d - D.n) * (-h) ≤ (d - D.n) * (D.b ^ 2 * D.x ^ 99) :=
    mul_le_mul_of_nonneg_left hcrude hdn_nonneg
  have hmiss2 : (d - D.n) * (D.b ^ 2 * D.x ^ 99) ≤ (4 / D.b ^ 2) * d * (D.b ^ 2 * D.x ^ 99) :=
    mul_le_mul_of_nonneg_right hdn_le hbx_nonneg
  have hmiss_cancel : (4 / D.b ^ 2) * d * (D.b ^ 2 * D.x ^ 99) = d * (4 * D.x ^ 99) := by
    field_simp [hb2_ne]
    ring
  have hnh : D.n * h = d * h + (d - D.n) * (-h) := by ring
  have hV : D.V ≤ d * h + (d - D.n) * (-h) := by
    calc D.V ≤ D.n * h := D.thmA_covolume
      _ = d * h + (d - D.n) * (-h) := hnh
  calc
    d * (D.mainHeight - 3 * L)
        ≤ D.V + 2 * D.δ := D.thmC_long
    _ ≤ (d * h + (d - D.n) * (-h)) + 2 * (5 * d * Real.log (1 + D.b ^ 2) * D.budget) := by
        linarith [D.thmAB_index]
    _ ≤ (d * h + d * (4 * D.x ^ 99)) + 2 * (5 * d * Real.log (1 + D.b ^ 2) * D.budget) := by
        linarith [hmiss1, hmiss2, hmiss_cancel]
    _ = d * (D.mainHeight - D.m * D.remainder + L + 4 * D.x ^ 99 +
          10 * Real.log (1 + D.b ^ 2) * D.budget) := by
        dsimp [h]
        ring

/-- Theorem S2-5 (`star_inequality` — Main Inequality (⋆) from `New/Main.lean:121-145`):
    Dividing the two-sided covolume squeeze by `d > 0` cancels `mainHeight` identically
    and yields `m * remainder ≤ (log b)² * budget`. -/
theorem stage2_star_inequality (D : CovolumeSqueezeData) :
    D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  have hboth := stage2_covolume_squeeze_before_div D
  have hdiv :
      D.mainHeight - 3 * (D.logB * D.budget) ≤
        D.mainHeight - D.m * D.remainder + D.logB * D.budget +
          4 * D.x ^ 99 + 10 * Real.log (1 + D.b ^ 2) * D.budget :=
    le_of_mul_le_mul_left hboth D.rowDim_pos
  have hcancel :
      D.m * D.remainder ≤
        4 * (D.logB * D.budget) + 4 * D.x ^ 99 + 10 * Real.log (1 + D.b ^ 2) * D.budget := by
    linarith
  exact le_trans hcancel D.scale_dominance

/- ============================================================================
   SECTION 5: WINDOW SHIFT & SQUARE-ROOT SAVING (`eventually_primeError_le_rpow`)
   Translated from `New/Main.lean` (L149-167)
   ============================================================================ -/

/-- Theorem S2-6 (Window-Shift Prime-Error Decomposition & Square-Root Saving):
    Combining `Data.remainder_eq` (`rem = a * (thick * (R_x - R_x1) + tops * R1_x1)`),
    `star_inequality` (`m * rem ≤ logB² * budget`), and the Pillar 0 window inequality
    `R_x1 - (tops / thick) * R1_x1 ≤ W_err` isolates `R_x` with the `1 / m` saving factor. -/
theorem stage2_primeError_bound_of_star_and_window
    {m a thick tops rem logB budget R_x R_x1 R1_x1 W_err : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hthick : 0 < thick)
    (hrem_eq : rem = a * (thick * (R_x - R_x1) + tops * R1_x1))
    (hstar : m * rem ≤ logB ^ 2 * budget)
    (hwin : R_x1 - (tops / thick) * R1_x1 ≤ W_err) :
    R_x ≤ (logB ^ 2 * budget) / (m * a * thick) + W_err := by
  have hden_pos : 0 < m * a * thick := mul_pos (mul_pos hm ha) hthick
  have hden_ne : m * a * thick ≠ 0 := ne_of_gt hden_pos
  have hthick_ne : thick ≠ 0 := ne_of_gt hthick
  have hdecomp :
      R_x = (m * rem) / (m * a * thick) + (R_x1 - (tops / thick) * R1_x1) := by
    rw [hrem_eq]
    field_simp [ne_of_gt hm, ne_of_gt ha, hthick_ne]
    ring
  have hquot : (m * rem) / (m * a * thick) ≤ (logB ^ 2 * budget) / (m * a * thick) :=
    div_le_div_of_nonneg_right hstar (le_of_lt hden_pos)
  linarith

/-- Theorem S2-7 (Full Stage 2 Endgame Assembly):
    Directly chains `CovolumeSqueezeData` (Theorems A, B, C) through `stage2_star_inequality`
    and `stage2_primeError_bound_of_star_and_window` into the final one-sided prime-error bound
    `R_x ≤ target` that feeds Stage 1 (`OneSidedCriterion` → `GRH` → `RH`). -/
theorem stage2_endgame_full_chain (D : CovolumeSqueezeData)
    {a thick tops R_x R_x1 R1_x1 W_err target : ℝ}
    (ha : 0 < a) (hthick : 0 < thick)
    (hrem_eq : D.remainder = a * (thick * (R_x - R_x1) + tops * R1_x1))
    (hwin : R_x1 - (tops / thick) * R1_x1 ≤ W_err)
    (htarget : (D.logB ^ 2 * D.budget) / (D.m * a * thick) + W_err ≤ target) :
    R_x ≤ target :=
  le_trans
    (stage2_primeError_bound_of_star_and_window D.m_pos ha hthick hrem_eq
      (stage2_star_inequality D) hwin)
    htarget

end Stage2EndgameSqueeze
