import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Certified Nontrivial Zero Localization Engine for `riemannZeta` (`RH-10`)

This module extends `chainsyncstore/lean4-zeta-adjudicator` (`RH-01`..`RH-09`) with an
unconditional Lean 4.15.0 + Mathlib critical-line zero-location engine for `riemannZeta`:

- Connects Mathlib's `completedRiemannZeta` on the critical line `criticalPoint t = 1/2 + I * t`
  directly to `riemannZeta` (`completedRiemannZeta (criticalPoint t) = 0 ↔ riemannZeta (criticalPoint t) = 0`).
- Proves **unconditional Schwarz reflection** `completedRiemannZeta (star s) = star (completedRiemannZeta s)`
  for all `s : ℂ` via the Dirichlet series + `Complex.Gamma_conj` on `{s | 1 < s.re}` and
  analytic continuation of `completedRiemannZeta₀` across `ℂ`.
- Deduces **unconditional critical-line realness** `(completedRiemannZeta (criticalPoint t)).im = 0`
  for every `t : ℝ`.
- Proves global continuity of `t ↦ (completedRiemannZeta (criticalPoint t)).re` on `ℝ`,
  the **unconditional IVT Sign-Change Zero-Location Theorem** `rh_10f_ivt_zero_locator`,
  and the Hardy $Z$-function locator `rh_10g_hardyZ_sign_change_implies_zero`.

Companion module `ZetaZeroBrackets.lean` provides `RH-11` (Riemann–Siegel $\vartheta(t)$,
Riemann–von Mangoldt identity, Gram points $g_0 \in [17, 19]$, $g_1 \in [23, 24]$) and `RH-12`
(certified interval-arithmetic bracketing and $N = 1$ Riemann–Siegel sign changes on
`[14, 15]`, `[20, 22]`, and `[24, 26]`).

Zero `sorry`, zero custom axioms.
-/

namespace ZetaZeroLocator

open Complex Real Set Filter
open scoped Topology

/-- Point `1/2 + i * t` on the critical line `Re(s) = 1/2`. -/
noncomputable def criticalPoint (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + (t : ℂ) * Complex.I

@[simp] lemma criticalPoint_re (t : ℝ) : (criticalPoint t).re = 1 / 2 := by
  unfold criticalPoint
  simp

@[simp] lemma criticalPoint_im (t : ℝ) : (criticalPoint t).im = t := by
  unfold criticalPoint
  simp

/-- Theorem RH-10a: Every point on the critical line is distinct from `0` and `1`. -/
theorem rh_10a_criticalPoint_ne_zero_ne_one (t : ℝ) :
    criticalPoint t ≠ 0 ∧ criticalPoint t ≠ 1 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
  · intro h
    have hre := congrArg Complex.re h
    simp at hre

/-- Theorem RH-10b: On the critical line `s = 1/2 + i*t`, Mathlib's `completedRiemannZeta`
    and `riemannZeta` have the exact same zeros. -/
theorem rh_10b_completedZeta_zero_iff_riemannZeta_zero (t : ℝ) :
    completedRiemannZeta (criticalPoint t) = 0 ↔ riemannZeta (criticalPoint t) = 0 := by
  have hs0 : criticalPoint t ≠ 0 := (rh_10a_criticalPoint_ne_zero_ne_one t).1
  have hre : 0 < (criticalPoint t).re := by rw [criticalPoint_re]; norm_num
  have hgamma : Complex.Gammaℝ (criticalPoint t) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos hre
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  simp [hgamma]

/-- Theorem RH-10c: On the critical line, `1 - s = star s`. -/
theorem rh_10c_criticalPoint_one_sub_eq_conj (t : ℝ) :
    1 - criticalPoint t = star (criticalPoint t) := by
  apply Complex.ext
  · simp [criticalPoint]; norm_num
  · simp [criticalPoint]

/-- Theorem RH-10d (General Critical-Line Realness):
    Any function `F : ℂ → ℂ` satisfying `F (1 - s) = F s` and Schwarz reflection
    `F (star s) = star (F s)` is purely real on the entire critical line (`(F (criticalPoint t)).im = 0`). -/
theorem rh_10d_critical_line_real_of_conj_symm (F : ℂ → ℂ)
    (hfe : ∀ s, F (1 - s) = F s)
    (hconj : ∀ s, F (star s) = star (F s)) (t : ℝ) :
    (F (criticalPoint t)).im = 0 := by
  have h1 : star (F (criticalPoint t)) = F (criticalPoint t) := by
    rw [← hconj, ← rh_10c_criticalPoint_one_sub_eq_conj, hfe]
  have him := congrArg Complex.im h1
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Helper: If `f : ℂ → ℂ` is entire, then its Schwarz reflection `s ↦ star (f (star s))` is entire. -/
private lemma differentiable_conj_comp_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun s : ℂ => star (f (star s))) := by
  intro s
  have hf' : HasDerivAt f (deriv f (star s)) (star s) := (hf (star s)).hasDerivAt
  suffices h : HasDerivAt (fun z : ℂ => star (f (star z))) (star (deriv f (star s))) s from
    h.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf' ⊢
  have hstar_nhds : Tendsto (fun t : ℂ => star t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun t : ℂ => star t) 0 := Complex.continuous_conj.continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => by
        simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
  have hcomp :
      Tendsto (fun t : ℂ => star ((star t)⁻¹ • (f (star s + star t) - f (star s))))
        (𝓝[≠] 0) (𝓝 (star (deriv f (star s)))) :=
    (Complex.continuous_conj.continuousAt.tendsto.comp (hf'.comp hstar_nhds))
  refine hcomp.congr fun t => ?_
  simp only [smul_eq_mul, star_mul', star_inv₀, star_sub, star_add, star_star]

/-- Helper: Schwarz reflection of `completedRiemannZeta` on the open half-plane `1 < s.re`. -/
private lemma completedRiemannZeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta (star s) = star (completedRiemannZeta s) := by
  have hs' : 1 < (star s).re := by simpa [Complex.star_def] using hs
  rw [completedZeta_eq_tsum_of_one_lt_re hs', completedZeta_eq_tsum_of_one_lt_re hs]
  have hpi_arg : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt Real.pi_pos)]
    exact Real.pi_ne_zero.symm
  have hpi_pow : (Real.pi : ℂ) ^ (-(star s) / 2) = star ((Real.pi : ℂ) ^ (-s / 2)) := by
    have hexp : -(star s) / 2 = star (-s / 2) := by
      simp [Complex.star_def]
    rw [hexp, Complex.star_def, Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hpi_arg,
      Complex.conj_ofReal]
  have hgamma : Complex.Gamma ((star s) / 2) = star (Complex.Gamma (s / 2)) := by
    have hexp : (star s) / 2 = star (s / 2) := by
      simp [Complex.star_def]
    rw [hexp, Complex.star_def, Complex.Gamma_conj]
  have htsum :
      (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (star s)) =
        star (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s) := by
    have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    have hmap : HasSum (fun n : ℕ => star ((1 : ℂ) / (n : ℂ) ^ s))
        (star (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s)) :=
      hsumm.hasSum.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
    rw [← hmap.tsum_eq]
    congr 1 with n
    by_cases hn : n = 0
    · subst hn
      have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
      have hs'0 : star s ≠ 0 := Complex.ne_zero_of_one_lt_re hs'
      rw [Nat.cast_zero, Complex.zero_cpow hs0, Complex.zero_cpow hs'0]
      simp
    · have hn_arg : (n : ℂ).arg ≠ Real.pi := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp]
        rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_ne_zero.symm
      simp only [Complex.star_def, map_div₀, map_one]
      rw [Complex.cpow_conj (n : ℂ) s hn_arg, Complex.conj_natCast]
  rw [hpi_pow, hgamma, htsum]
  simp only [star_mul']

/-- Theorem RH-10d' (Unconditional Schwarz Reflection for `completedRiemannZeta`):
    For every `s : ℂ`, `completedRiemannZeta (star s) = star (completedRiemannZeta s)`.
    Proved by analytic continuation of `completedRiemannZeta₀` from `{s | 1 < s.re}` to `ℂ`. -/
theorem rh_10d_completedRiemannZeta_conj (s : ℂ) :
    completedRiemannZeta (star s) = star (completedRiemannZeta s) := by
  have h0_eq : ∀ z : ℂ, completedRiemannZeta₀ z = star (completedRiemannZeta₀ (star z)) := by
    have hf : AnalyticOnNhd ℂ completedRiemannZeta₀ Set.univ :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        differentiable_completedZeta₀.differentiableOn
    have hg : AnalyticOnNhd ℂ (fun z : ℂ => star (completedRiemannZeta₀ (star z))) Set.univ :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        (differentiable_conj_comp_conj differentiable_completedZeta₀).differentiableOn
    have hev : completedRiemannZeta₀ =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ => star (completedRiemannZeta₀ (star z))) := by
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
      refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz => ?_
      have hcz := completedRiemannZeta_conj_of_one_lt_re hz
      have h1 := completedRiemannZeta_eq z
      have h2 := completedRiemannZeta_eq (star z)
      have h3 : star (completedRiemannZeta (star z)) = completedRiemannZeta z := by
        rw [hcz, star_star]
      have h4 : star (completedRiemannZeta₀ (star z)) - 1 / z - 1 / (1 - z) =
          completedRiemannZeta₀ z - 1 / z - 1 / (1 - z) := by
        calc
          star (completedRiemannZeta₀ (star z)) - 1 / z - 1 / (1 - z)
              = star (completedRiemannZeta₀ (star z) - 1 / star z - 1 / (1 - star z)) := by
                simp only [star_sub, star_div₀, star_one, star_star]
          _ = star (completedRiemannZeta (star z)) := by rw [← h2]
          _ = completedRiemannZeta z := h3
          _ = completedRiemannZeta₀ z - 1 / z - 1 / (1 - z) := h1
      exact (sub_left_inj.mp (sub_left_inj.mp h4)).symm
    have heqOn := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
    intro z
    exact heqOn (Set.mem_univ z)
  have h0_conj : completedRiemannZeta₀ (star s) = star (completedRiemannZeta₀ s) := by
    have := h0_eq (star s)
    simpa [star_star] using this
  rw [completedRiemannZeta_eq (star s), completedRiemannZeta_eq s, h0_conj]
  simp only [star_sub, star_div₀, star_one]

/-- Theorem RH-10d'' (Unconditional Critical-Line Realness of `completedRiemannZeta`):
    For every real `t`, `completedRiemannZeta (1/2 + i*t)` has zero imaginary part. -/
theorem rh_10d_completedRiemannZeta_real_on_critical_line (t : ℝ) :
    (completedRiemannZeta (criticalPoint t)).im = 0 :=
  rh_10d_critical_line_real_of_conj_symm
    completedRiemannZeta
    completedRiemannZeta_one_sub
    rh_10d_completedRiemannZeta_conj
    t

/-- Theorem RH-10e (Global Continuity of `Re Λ(1/2 + i*t)` on `ℝ`):
    Because `completedRiemannZeta` is differentiable away from `0` and `1`, its real part
    along the critical line is continuous on all of `ℝ`. -/
theorem rh_10e_continuous_completedZeta_on_critical_line :
    Continuous (fun t : ℝ => (completedRiemannZeta (criticalPoint t)).re) := by
  have hcrit : Continuous criticalPoint := by
    unfold criticalPoint
    fun_prop
  have hcomp : Continuous (fun t : ℝ => completedRiemannZeta (criticalPoint t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff : DifferentiableAt ℂ completedRiemannZeta (criticalPoint t) :=
      differentiableAt_completedZeta
        (rh_10a_criticalPoint_ne_zero_ne_one t).1
        (rh_10a_criticalPoint_ne_zero_ne_one t).2
    exact hdiff.continuousAt.comp hcrit.continuousAt
  exact Complex.continuous_re.comp hcomp

/-- Theorem RH-10f (Unconditional IVT Sign-Change Zero Locator for `riemannZeta`):
    If `a ≤ b` and `Re Λ(1/2 + i*t)` changes sign between `a` and `b`, then there exists
    a certified nontrivial zero `γ ∈ [a, b]` with `riemannZeta (1/2 + i*γ) = 0`.
    No critical-line realness hypothesis is required (discharged by
    `rh_10d_completedRiemannZeta_real_on_critical_line`). -/
theorem rh_10f_ivt_zero_locator {a b : ℝ} (hab : a ≤ b)
    (hsign : (completedRiemannZeta (criticalPoint a)).re *
      (completedRiemannZeta (criticalPoint b)).re < 0) :
    ∃ γ ∈ Set.Icc a b, riemannZeta (criticalPoint γ) = 0 := by
  set f : ℝ → ℝ := fun t => (completedRiemannZeta (criticalPoint t)).re
  have hcont : ContinuousOn f (Set.Icc a b) :=
    rh_10e_continuous_completedZeta_on_critical_line.continuousOn
  have hzero_re : ∃ γ ∈ Set.Icc a b, f γ = 0 := by
    rcases mul_neg_iff.mp hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · have h0 : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hneg, le_of_lt hpos⟩
      exact intermediate_value_Icc' hab hcont h0
    · have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt hneg, le_of_lt hpos⟩
      exact intermediate_value_Icc hab hcont h0
  rcases hzero_re with ⟨γ, hγ, hfre⟩
  refine ⟨γ, hγ, (rh_10b_completedZeta_zero_iff_riemannZeta_zero γ).mp ?_⟩
  apply Complex.ext
  · exact hfre
  · exact rh_10d_completedRiemannZeta_real_on_critical_line γ

/-- Hardy's `Z`-function given a real phase function `θ : ℝ → ℝ`:
    `hardyZ θ t = Re(exp(i * θ t) * ζ(1/2 + i * t))`. -/
noncomputable def hardyZ (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Complex.exp ((θ t : ℂ) * Complex.I) * riemannZeta (criticalPoint t)).re

/-- Theorem RH-10g (IVT Sign-Change Zero Locator for Hardy's `Z`-Function):
    Whenever `hardyZ θ` is continuous on `[a, b]`, the rotated zeta value has zero imaginary
    part on `[a, b]`, and `hardyZ θ a * hardyZ θ b < 0`, there exists a certified nontrivial
    zero `γ ∈ [a, b]` with `riemannZeta (1/2 + i*γ) = 0`. -/
theorem rh_10g_hardyZ_sign_change_implies_zero (θ : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (hardyZ θ) (Set.Icc a b))
    (hreal : ∀ t ∈ Set.Icc a b,
      (Complex.exp ((θ t : ℂ) * Complex.I) * riemannZeta (criticalPoint t)).im = 0)
    (hsign : hardyZ θ a * hardyZ θ b < 0) :
    ∃ γ ∈ Set.Icc a b, riemannZeta (criticalPoint γ) = 0 := by
  have hzero : ∃ γ ∈ Set.Icc a b, hardyZ θ γ = 0 := by
    rcases mul_neg_iff.mp hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · exact intermediate_value_Icc' hab hcont ⟨le_of_lt hneg, le_of_lt hpos⟩
    · exact intermediate_value_Icc hab hcont ⟨le_of_lt hneg, le_of_lt hpos⟩
  rcases hzero with ⟨γ, hγ, hZ0⟩
  have hprod0 : Complex.exp ((θ γ : ℂ) * Complex.I) * riemannZeta (criticalPoint γ) = 0 := by
    apply Complex.ext
    · exact hZ0
    · exact hreal γ hγ
  exact ⟨γ, hγ, (mul_eq_zero.mp hprod0).resolve_left (Complex.exp_ne_zero _)⟩

end ZetaZeroLocator
