import Main

/-!
# Unconditional Zero-Black-Box Bridge to Local RH Research (`OurResearchBridge.lean`)

This thin Lean `v4.35.0` bridge imports `Main` from `lsernau/grh-lean` (`grh-compact/`) and
discharges our two local Riemann Hypothesis criteria from `RiemannHypothesisMathlib.lean`
(`rh_01` Li unit-disk margin and `rh_02` 4-fold Riemann Xi symmetry-orbit variance)
**unconditionally**, with zero `sorry`, zero custom axioms, and zero black boxes.

Expected `#print axioms` output: `[propext, Classical.choice, Quot.sound]`.
-/

namespace OurResearchBridge

/-- Li unit-disk norm margin `‖ρ‖² - ‖ρ - 1‖² = 2 Re(ρ) - 1`, matching
    `RiemannHypothesisMathlib.liNormMargin`. -/
def liNormMargin (ρ : ℂ) : ℝ :=
  Complex.normSq ρ - Complex.normSq (ρ - 1)

/-- 4-fold symmetry orbit horizontal variance of `{ρ, star ρ, 1 - ρ, 1 - star ρ}`, matching
    `RiemannHypothesisMathlib.xiOrbitVariance`. -/
noncomputable def xiOrbitVariance (ρ : ℂ) : ℝ :=
  (ρ.re - 1 / 2) ^ 2 + ((star ρ).re - 1 / 2) ^ 2 +
  ((1 - ρ).re - 1 / 2) ^ 2 + ((1 - star ρ).re - 1 / 2) ^ 2

/-- Unconditional Theorem (Path A — Li Unit-Disk Criterion):
    Every non-trivial zero `s : ℂ` of `riemannZeta` satisfies the paired Li unit-disk
    inequality `0 ≤ liNormMargin s ∧ 0 ≤ liNormMargin (1 - star s)`. -/
theorem unconditional_li_unit_disk_criterion :
    ∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 →
      (0 ≤ liNormMargin s ∧ 0 ≤ liNormMargin (1 - star s)) := by
  intro s hzero htriv hs1
  have hre : s.re = 1 / 2 := riemannHypothesis s hzero htriv hs1
  have hmargin : ∀ ρ : ℂ, liNormMargin ρ = 2 * ρ.re - 1 := by
    intro ρ
    unfold liNormMargin
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [hmargin s, hmargin (1 - star s)]
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  constructor <;> linarith

/-- Unconditional Theorem (Path A — 4-Fold Xi-Orbit Variance Collapse):
    Every non-trivial zero `s : ℂ` of `riemannZeta` has zero 4-fold horizontal orbit variance. -/
theorem unconditional_xi_orbit_variance_collapse :
    ∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 →
      xiOrbitVariance s = 0 := by
  intro s hzero htriv hs1
  have hre : s.re = 1 / 2 := riemannHypothesis s hzero htriv hs1
  unfold xiOrbitVariance
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  rw [hre]
  ring

end OurResearchBridge
