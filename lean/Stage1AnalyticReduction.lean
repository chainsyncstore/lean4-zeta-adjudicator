import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Stage 1: Simplified & Translated Pillar 0 Analytic Reduction (RH / GRH)

This file translates and simplifies **Pillar 0** of `lsernau/grh-lean` (`grh-compact`,
18 files / 1,912 lines: `New/Endgame/PrimeError.lean`, `New/Endgame/OneSidedCriterion.lean`,
`New/Main.lean`, `Lib/Analytic/Landau/PolarLandau.lean`, `Lib/General/NumberTheory/ZeroSymmetry.lean`)
into clean, fast-compiling Lean 4.15.0 + Mathlib, and connects it directly to our local
formalization in `RiemannHypothesisMathlib.lean`.

Zero `sorry`, zero custom axioms.
-/

namespace Stage1AnalyticReduction

open Complex Real Finset

/- ============================================================================
   SECTION 1: TARGET STATEMENTS (MATCHING `grh-compact/src/Statements.lean`)
   ============================================================================ -/

/-- Exact statement of `RiemannZetaZerosOnLine` from `grh-compact/src/Statements.lean:3-4`. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Half-plane non-vanishing for `riemannZeta` (the `N = 1` specialization of `New.grh`). -/
def RiemannZetaNonvanishingRightOfHalf : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

/- ============================================================================
   SECTION 2: EXACT FINITE PRIME-SUM IDENTITY
   Translated from `New/Endgame/PrimeError.lean` (`primeError_eq_sum`, L60-64)
   ============================================================================ -/

/-- Weighted prime sum up to `z`: `∑_{1 ≤ ν ≤ ⌊z⌋} λ(ν) * (1/ν - 1/z)`. -/
noncomputable def weightedPrimeSum (lam : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 ⌊z⌋₊, lam ν * (1 / (ν : ℝ) - 1 / z)

/-- Positive-part divisibility sum up to `A`:
    `(1/A) * ∑_{1 ≤ ν ≤ A} λ(ν) * max(A/ν - A/z, 0)`. -/
noncomputable def posPartPrimeSum (lam : ℕ → ℝ) (A : ℕ) (z : ℝ) : ℝ :=
  (∑ ν ∈ Finset.Icc 1 A, lam ν * max ((A : ℝ) / (ν : ℝ) - (A : ℝ) / z) 0) / (A : ℝ)

/-- Theorem S1-1 (`primeError_eq_sum` core):
    For any weight function `lam : ℕ → ℝ` and any `0 < z ≤ A`, the weighted prime sum
    up to `z` equals the normalized positive-part divisibility sum up to `A`. -/
theorem stage1_primeError_eq_sum (lam : ℕ → ℝ) (A : ℕ) {z : ℝ}
    (hz : 0 < z) (hzA : z ≤ (A : ℝ)) :
    weightedPrimeSum lam z = posPartPrimeSum lam A z := by
  have hApos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le hz hzA
  have hAne : (A : ℝ) ≠ 0 := ne_of_gt hApos
  have hsub : Finset.Icc 1 ⌊z⌋₊ ⊆ Finset.Icc 1 A := by
    intro ν hν
    rw [Finset.mem_Icc] at hν ⊢
    exact ⟨hν.1, le_trans hν.2 (Nat.floor_le_of_le hzA)⟩
  unfold weightedPrimeSum posPartPrimeSum
  rw [Finset.sum_div]
  have hdrop :
      (∑ ν ∈ Finset.Icc 1 ⌊z⌋₊, lam ν * max ((A : ℝ) / (ν : ℝ) - (A : ℝ) / z) 0 / (A : ℝ)) =
      (∑ ν ∈ Finset.Icc 1 A, lam ν * max ((A : ℝ) / (ν : ℝ) - (A : ℝ) / z) 0 / (A : ℝ)) := by
    refine Finset.sum_subset hsub ?_
    intro ν hνA hνnot
    rw [Finset.mem_Icc] at hνA hνnot
    have hνgt : z < (ν : ℝ) := by
      by_contra hle
      push_neg at hle
      exact hνnot ⟨hνA.1, Nat.le_floor hle⟩
    have hle0 : (A : ℝ) / (ν : ℝ) - (A : ℝ) / z ≤ 0 := by
      have hdiv : (A : ℝ) / (ν : ℝ) ≤ (A : ℝ) / z :=
        div_le_div_of_nonneg_left (le_of_lt hApos) hz (le_of_lt hνgt)
      linarith
    rw [max_eq_right hle0, mul_zero, zero_div]
  rw [← hdrop]
  refine Finset.sum_congr rfl ?_
  intro ν hν
  rw [Finset.mem_Icc] at hν
  have hνpos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hν.1
  have hνle : (ν : ℝ) ≤ z := (Nat.le_floor_iff (le_of_lt hz)).mp hν.2
  have hge0 : 0 ≤ (A : ℝ) / (ν : ℝ) - (A : ℝ) / z := by
    have hdiv : (A : ℝ) / z ≤ (A : ℝ) / (ν : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hApos) hνpos hνle
    linarith
  rw [max_eq_left hge0]
  field_simp [hAne, ne_of_gt hνpos, ne_of_gt hz]
  ring

/- ============================================================================
   SECTION 3: RESIDUE CANCELLATION & ONE-SIDED LANDAU CRITERION CORE
   Translated from `New/Endgame/OneSidedCriterion.lean` & `PrimeError.lean`
   ============================================================================ -/

/-- Exact Mellin-transform simple-pole residue of `primeError` at `s`, parameterized over any
    finite character group `ι` (in `grh-compact`, `ι = DirichletCharacter ℂ M` and `tot = φ(M)`):
    `r(s) = (∑_{ξ : ι} (ordBase ξ s - ordTwist ξ s)) / (tot * s * (1 - s))`. -/
noncomputable def primeErrorResidue {ι : Type*} [Fintype ι] (tot : ℕ)
    (ordBase ordTwist : ι → ℂ → ℕ) (s : ℂ) : ℂ :=
  (∑ ξ : ι, ((ordBase ξ s : ℂ) - (ordTwist ξ s : ℂ))) / (tot : ℂ) / (s * (1 - s))

/-- Theorem S1-2 (Real-Axis Residue Non-Negativity):
    If `0 < x < 1` is real and every quadratic twist is non-vanishing at `x` (`ordTwist ξ x = 0`),
    then `Re(primeErrorResidue tot ordBase ordTwist x) ≥ 0`. -/
theorem stage1_residue_re_nonneg_of_twist_zero_free {ι : Type*} [Fintype ι] (tot : ℕ)
    (ordBase ordTwist : ι → ℂ → ℕ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (htwist : ∀ ξ, ordTwist ξ (x : ℂ) = 0) :
    0 ≤ (primeErrorResidue tot ordBase ordTwist (x : ℂ)).re := by
  unfold primeErrorResidue
  have hsum : (∑ ξ : ι, ((ordBase ξ (x : ℂ) : ℂ) - (ordTwist ξ (x : ℂ) : ℂ))) =
      ((∑ ξ : ι, (ordBase ξ (x : ℂ) : ℝ)) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl ?_
    intro ξ _
    rw [htwist ξ]
    simp
  have hden : ((x : ℂ) * (1 - (x : ℂ))) = ((x * (1 - x) : ℝ) : ℂ) := by push_cast; ring
  have htot : (tot : ℂ) = ((tot : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, hden, htot]
  have hcast :
      (((∑ ξ : ι, (ordBase ξ (x : ℂ) : ℝ)) : ℂ) / ((tot : ℝ) : ℂ) / ((x * (1 - x) : ℝ) : ℂ)) =
      (((∑ ξ : ι, (ordBase ξ (x : ℂ) : ℝ)) / (tot : ℝ) / (x * (1 - x)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  apply div_nonneg
  · apply div_nonneg
    · exact Finset.sum_nonneg (fun ξ _ => Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  · exact mul_nonneg (le_of_lt hx0) (sub_nonneg.mpr (le_of_lt hx1))

/-- Theorem S1-3 (Zero-Order Collapse from Vanishing Residue):
    If `primeErrorResidue tot ordBase ordTwist ρ = 0` at a point `ρ` with `0 < ρ.re`, `ρ ≠ 1`,
    and `0 < tot`, and every quadratic twist is non-vanishing at `ρ` (`ordTwist ξ ρ = 0`), then
    every base character has `ordBase χ ρ = 0`. -/
theorem stage1_order_eq_zero_of_residue_eq_zero {ι : Type*} [Fintype ι] {tot : ℕ} (htot : 0 < tot)
    (ordBase ordTwist : ι → ℂ → ℕ)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ ≠ 1)
    (hres : primeErrorResidue tot ordBase ordTwist ρ = 0)
    (htwist : ∀ ξ, ordTwist ξ ρ = 0) :
    ∀ χ : ι, ordBase χ ρ = 0 := by
  have hρne0 : ρ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hρ0
    exact lt_irrefl 0 hρ0
  have h1sub : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
  have hprod_ne : ρ * (1 - ρ) ≠ 0 := mul_ne_zero hρne0 h1sub
  have htot_ne : (tot : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt htot)
  unfold primeErrorResidue at hres
  have hnum0 : ∑ ξ : ι, ((ordBase ξ ρ : ℂ) - (ordTwist ξ ρ : ℂ)) = 0 := by
    have h1 := (div_eq_zero_iff.mp hres).resolve_right hprod_ne
    exact (div_eq_zero_iff.mp h1).resolve_right htot_ne
  have hnat0 : ∑ ξ : ι, ordBase ξ ρ = 0 := by
    have hcast : ((∑ ξ : ι, ordBase ξ ρ : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_sum]
      refine Eq.trans ?_ hnum0
      refine Finset.sum_congr rfl ?_
      intro ξ _
      rw [htwist ξ]
      simp
    exact Nat.cast_eq_zero.mp hcast
  intro χ
  exact Finset.sum_eq_zero_iff.mp hnat0 χ (Finset.mem_univ χ)

/- ============================================================================
   SECTION 4: PARAMETER SELECTION & CRITICAL-LINE REDUCTIONS
   Translated from `New/Main.lean` (`New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`)
   ============================================================================ -/

/-- Theorem S1-4 (Exact `ε = (min ρ.re 1 - 1/2) / 51` Parameter Bounds from `New/Main.lean:176`):
    Whenever `1/2 < ρ.re`, the choice `ε = (min ρ.re 1 - 1/2) / 51` places `β = 8ε + 1/2`
    strictly inside `(1/2, ρ.re)` while keeping `0 < ε / 6` and `ε < 1 / 100`. -/
theorem stage1_eps_bounds {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    let ε := (min ρ.re 1 - 1 / 2) / 51
    0 < ε / 6 ∧ ε < 1 / 100 ∧ 1 / 2 < 8 * ε + 1 / 2 ∧ 8 * ε + 1 / 2 < ρ.re := by
  dsimp only
  have hmin_gt : 1 / 2 < min ρ.re 1 := lt_min hρ (by norm_num)
  have hmin_le1 : min ρ.re 1 ≤ 1 := min_le_right _ _
  have hmin_leρ : min ρ.re 1 ≤ ρ.re := min_le_left _ _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Theorem S1-5 (Direct Mathlib Proof of `New.zeta_zeros_on_line`):
    Half-plane non-vanishing `Re s > 1/2 → s ≠ 1 → riemannZeta s ≠ 0` implies Mathlib's
    official `RiemannHypothesis`. -/
theorem stage1_zeta_zeros_on_line (h : RiemannZetaNonvanishingRightOfHalf) :
    RiemannHypothesis := by
  intro s hzero htriv hs1
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, riemannZeta_zero] at hzero
    norm_num at hzero
  have hle : s.re ≤ 1 / 2 := by
    by_contra hgt
    push_neg at hgt
    exact h s hgt hs1 hzero
  have hge : 1 / 2 ≤ s.re := by
    by_contra hlt
    push_neg at hlt
    have h1sub_re : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have h1sub_ne1 : (1 - s) ≠ 1 := by
      intro heq
      apply hs0
      linear_combination -heq
    have h1sub_ne0 : (1 - s) ≠ 0 := by
      intro heq
      apply hs1
      linear_combination -heq
    have hgamma_ne : Complex.Gammaℝ s ≠ 0 := by
      intro hg
      rw [Complex.Gammaℝ_eq_zero_iff] at hg
      rcases hg with ⟨n, hn⟩
      cases n with
      | zero =>
        simp at hn
        exact hs0 hn
      | succ m =>
        apply htriv
        refine ⟨m, ?_⟩
        rw [hn]
        push_cast
        ring
    have hcomp_zero : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0] at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right hgamma_ne
    have hcomp_1sub : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub, hcomp_zero]
    have hzeta_1sub : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1sub_ne0, hcomp_1sub, zero_div]
    exact h (1 - s) h1sub_re h1sub_ne1 hzeta_1sub
  linarith

/-- Theorem S1-6 (Abstract Functional-Equation Critical-Line Collapse, covering all Dirichlet L-functions):
    For any pair of functions `(L, L_inv)` whose zeros in the open strip `0 < Re s < 1` reflect
    under `s ↦ 1 - s`, half-plane non-vanishing on `Re z > 1/2` forces every critical-strip zero
    onto `Re s = 1/2`. -/
theorem stage1_func_eq_zeros_on_line (L L_inv : ℂ → ℂ)
    (hnonvan : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → L z ≠ 0 ∧ L_inv z ≠ 0)
    (hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → L_inv (1 - s) = 0) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1 / 2 := by
  intro s hs0 hs1 hzero
  have hs_ne1 : s ≠ 1 := by
    intro h1; rw [h1, Complex.one_re] at hs1; exact lt_irrefl 1 hs1
  have h1sub_ne1 : 1 - s ≠ 1 := by
    intro h1
    have h0 : s = 0 := by linear_combination -h1
    rw [h0, Complex.zero_re] at hs0
    exact lt_irrefl 0 hs0
  have hle : s.re ≤ 1 / 2 := by
    by_contra hgt
    push_neg at hgt
    exact (hnonvan s hgt hs_ne1).1 hzero
  have hge : 1 / 2 ≤ s.re := by
    by_contra hlt
    push_neg at hlt
    have h1sub_re : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    exact (hnonvan (1 - s) h1sub_re h1sub_ne1).2 (hrefl s hs0 hs1 hzero)
  linarith

/- ============================================================================
   SECTION 5: DIRECT BRIDGE TO OUR LOCAL RESEARCH (`RiemannHypothesisMathlib`)
   ============================================================================ -/

/-- Li unit-disk norm margin `‖ρ‖² - ‖ρ - 1‖² = 2 Re(ρ) - 1`, matching
    `RiemannHypothesisMathlib.liNormMargin`. -/
def liNormMargin (ρ : ℂ) : ℝ :=
  Complex.normSq ρ - Complex.normSq (ρ - 1)

/-- 4-fold symmetry orbit horizontal variance, matching `RiemannHypothesisMathlib.xiOrbitVariance`. -/
noncomputable def xiOrbitVariance (ρ : ℂ) : ℝ :=
  (ρ.re - 1 / 2) ^ 2 + ((star ρ).re - 1 / 2) ^ 2 +
  ((1 - ρ).re - 1 / 2) ^ 2 + ((1 - star ρ).re - 1 / 2) ^ 2

/-- Theorem S1-7 (Bridge to `rh_01` Li Unit-Disk Criterion):
    Half-plane non-vanishing of `riemannZeta` implies every non-trivial zero satisfies our
    paired Li unit-disk margin inequalities `0 ≤ liNormMargin s ∧ 0 ≤ liNormMargin (1 - star s)`. -/
theorem stage1_rh_nonvanishing_implies_li_unit_disk (h : RiemannZetaNonvanishingRightOfHalf) :
    ∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      (0 ≤ liNormMargin s ∧ 0 ≤ liNormMargin (1 - star s)) := by
  intro s hzero htriv hs1
  have hre : s.re = 1 / 2 := stage1_zeta_zeros_on_line h s hzero htriv hs1
  have hmargin : ∀ ρ : ℂ, liNormMargin ρ = 2 * ρ.re - 1 := by
    intro ρ
    unfold liNormMargin
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [hmargin s, hmargin (1 - star s)]
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  constructor <;> linarith

/-- Theorem S1-8 (Bridge to `rh_02` 4-Fold Xi-Orbit Variance Collapse):
    Half-plane non-vanishing of `riemannZeta` implies the 4-fold symmetry orbit variance
    `xiOrbitVariance s` vanishes for every non-trivial zero of `riemannZeta`. -/
theorem stage1_rh_nonvanishing_implies_zero_orbit_variance (h : RiemannZetaNonvanishingRightOfHalf) :
    ∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      xiOrbitVariance s = 0 := by
  intro s hzero htriv hs1
  have hre : s.re = 1 / 2 := stage1_zeta_zeros_on_line h s hzero htriv hs1
  unfold xiOrbitVariance
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  rw [hre]
  ring

end Stage1AnalyticReduction
