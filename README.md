# lean4-zeta-adjudicator

[![Lean 4.15.0](https://img.shields.io/badge/Lean-v4.15.0-blue)](./lean/RiemannHypothesisMathlib.lean) [![Mathlib v4.15.0](https://img.shields.io/badge/Mathlib-v4.15.0-purple)](./lean/RiemannHypothesisMathlib.lean) [![Zero Sorrys](https://img.shields.io/badge/sorry-0-brightgreen)](./lean/RiemannHypothesisMathlib.lean) [![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](./LICENSE)

This repository provides machine-checked **Lean 4.15.0** formalizations of analytic equivalences for `RiemannHypothesis`, unconditional Euler–Maclaurin and Taylor/Padé bounds on `Real.eulerMascheroniConstant` ($\gamma$) and Robin's $n = 5040$ threshold, degree-4 and degree-6 Fejér–Kondratiev trigonometric polynomials with formal Landau–de la Vallée Poussin zero-free region deductions, Weil explicit-formula spectral pairing positivity, counterexamples to symmetry-only shortcut lemmas, and a **13-stage, 99-theorem modular Lean 4.15.0 distillation** of the proof spine and quantitative cores of [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (`grh-compact/`, Levent Alpöge & Claude's formal GRH/RH proof, compressed by Luke Sernau), alongside a standalone **LaTeX** manuscript ([`latex/riemann_hypothesis_adjudication.tex`](./latex/riemann_hypothesis_adjudication.tex)) and unified **Master Research Monograph** ([`docs/grh-translation/RH_GRH_SIMPLIFIED_MASTER_MONOGRAPH.md`](./docs/grh-translation/RH_GRH_SIMPLIFIED_MASTER_MONOGRAPH.md)):

1. **Analytic `Mathlib` v4.15.0 Formalization over $\mathbb{C}$ and $\mathbb{R}$** ([`lean/RiemannHypothesisMathlib.lean`](./lean/RiemannHypothesisMathlib.lean)):
   - Directly imports Mathlib's official `riemannZeta` and `RiemannHypothesis` (`Mathlib.NumberTheory.LSeries.RiemannZeta`), `Real.eulerMascheroniConstant` and `harmonic` (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`), `Real.log`, `Real.exp`, `Real.cos`, `Complex.normSq`, and `Nat.divisors`.
   - Proves direct biconditional ($\leftrightarrow$) equivalences over $\mathbb{C}$ (`rh_01_mathlib_riemannHypothesis_iff_li_unit_disk` and `rh_02_mathlib_riemannHypothesis_iff_zero_orbit_variance`), complex-analytic counterexamples to symmetry-only candidate lemmas (`RH-03`..`RH-05`), single conjugate-pair Hadamard quadratic factor positivity (`RH-06`), **unconditional Euler–Maclaurin and Taylor/Padé bounds** proving `Real.eulerMascheroniConstant < 28861 / 50000` and `Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 5040) < 191 / 50 < 19344 / 5040` inside the Lean 4 kernel (`RH-07`), **degree-4 and degree-6 Fejér–Kondratiev trigonometric polynomials** together with the **Analytic Zero-Free Region Deduction Theorem** (`RH-08`), and **Weil Explicit-Formula Symmetric Spectral Pairing** on-line positivity versus off-line negativity witnesses (`RH-09`).
2. **Zero-Dependency Core Lean 4 Formalization** ([`lean/RiemannHypothesisAdjudication.lean`](./lean/RiemannHypothesisAdjudication.lean)):
   - Verified in $< 2$ seconds using only the Lean 4 standard prelude (`Int` / `omega` / `decide`) without downloading Mathlib.

---

## Mathematical Overview (`RH-01` through `RH-09`)

### 1. Unconditional Structural Equivalences, Euler–Mascheroni Transcendental Bounds, Zero-Free Region Deductions & Spectral Positivity (`RH-01`, `RH-02`, `RH-06`, `RH-07`, `RH-08`, `RH-09` — PROVEN)
- **`RH-01` (Li–Bombieri Conformal Unit-Disk Equivalence over $\mathbb{C}$ & Mathlib `riemannZeta` Bridge)**:
  Defines `liNormMargin (ρ : ℂ) : ℝ := Complex.normSq ρ - Complex.normSq (ρ - 1)`. Proves that $\operatorname{Im}(\rho)$ cancels identically (`liNormMargin ρ = 2 * ρ.re - 1`), establishes exact antisymmetry `liNormMargin ρ + liNormMargin (1 - star ρ) = 0` and the Sum-of-Squares identity `liNormMargin ρ * (-liNormMargin (1 - star ρ)) = (2 * ρ.re - 1)^2 ≥ 0`, and proves the direct biconditional equivalence with Mathlib's `RiemannHypothesis` predicate (`rh_01_mathlib_riemannHypothesis_iff_li_unit_disk`).
- **`RH-02` (Completed $\xi(s)$ 4-Fold Zero Orbit Variance Collapse over $\mathbb{C}$ & Mathlib `riemannZeta` Bridge)**:
  For the 4-element symmetry orbit $\{\rho, \bar{\rho}, 1-\rho, 1-\bar{\rho}\} \subset \mathbb{C}$, proves that the real-part sum is invariantly $2$ (`xiOrbitRealSum ρ = 2`), the horizontal variance from $\frac{1}{2}$ equals `(2 * ρ.re - 1)^2 ≥ 0`, and critical-line localization holds if and only if `xiOrbitVariance s = 0` for every non-trivial zero of `riemannZeta` (`rh_02_mathlib_riemannHypothesis_iff_zero_orbit_variance`).
- **`RH-06` (Single Conjugate-Pair Quadratic Factor Positivity over $\mathbb{C}$)**:
  For real $s \in \mathbb{R}$ and complex $\rho \in \mathbb{C}$, proves that the single conjugate-pair factor `hadamardConjugatePair s ρ := ((s : ℂ) - ρ) * ((s : ℂ) - star ρ)` has zero imaginary part and real part equal to `(s - ρ.re)^2 + ρ.im^2 ≥ 0` (strictly positive whenever `ρ.im ≠ 0`; extending factorwise positivity to global infinite products requires separate analytic convergence theorems).
- **`RH-07` (Unconditional Second-Order Euler–Maclaurin Bound on `Real.eulerMascheroniConstant` & Complete Robin $n = 5040$ Certification over $\mathbb{R}$)**:
  Defines the second-order Euler–Maclaurin sequence `eulerMaclaurinSeq2 (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - (1 / (2 * n) - 1 / (12 * n^2))` (for $n \ge 1$), proves `strictAnti_eulerMaclaurinSeq2` via the 5-term logarithmic series bound `Real.hasSum_pow_div_log_of_abs_lt_one` and the exact quartic-cancellation remainder identity `12 * (x + 1)^2 * (2 * (x - 5/4)^2 + 15/8) > 0`, and evaluates at $n = 8 = 2^3$ using `Real.log_two_gt_d9` to prove unconditionally inside Lean 4:
  $$\texttt{Real.eulerMascheroniConstant} \;<\; \frac{28861}{50000} \;=\; 0.57722$$
  (`eulerMascheroniConstant_lt_28861_div_50000`, sharpening Mathlib's `eulerMascheroniConstant_lt_two_thirds` from $2/3$ to within $4.34 \times 10^{-6}$ of $\gamma$). Combining this with iterated Taylor/Padé bounds (`rh_07_unconditional_log_and_robin_5040_bounds` and `rh_07_tight_191_div_50`) proves `rh_07_eulerMascheroni_robin_5040_unconditional`:
  $$\exp(\texttt{Real.eulerMascheroniConstant}) \log\log(5040) \;<\; \frac{191}{50} \;<\; \frac{19344}{5040} \;=\; \frac{\sum_{d \mid 5040} d}{5040}.$$
- **`RH-08` (Degree-4 & Degree-6 Fejér–Kondratiev Trigonometric Polynomials & Analytic Zero-Free Region Deduction over $\mathbb{R}$)**:
  1. Proves global non-negativity of the degree-4 polynomial `kondratievTrigPoly4 θ = 2*(3 + 7*cos θ + 4*cos^2 θ)^2 ≥ 0` (`rh_08_kondratiev_deg4_trig_poly_pos_and_sharper`) and the degree-6 polynomial `kondratievTrigPoly6 θ = 506 + 878*cos θ + 568*cos(2θ) + 264*cos(3θ) + 81*cos(4θ) + 14*cos(5θ) + cos(6θ) = 2*(3 + 13*cos θ + 14*cos^2 θ + 4*cos^3 θ)^2 = 2*(10 + 16*cos θ + 7*cos(2θ) + cos(3θ))^2 ≥ 0` (`rh_08_kondratiev_deg6_trig_poly_pos_and_sharper`).
  2. Proves the **Analytic Zero-Free Region Deduction Theorem** (`rh_08_analytic_zero_free_region_from_trig_poly`): for any trigonometric parameters $0 < a_0 < a_1$ and $S_{\mathrm{pos}} = \sum_{k=1}^d a_k > 0$, if at $\sigma = 1 + \frac{a_1 - a_0}{2 S_{\mathrm{pos}} M_{\log}} > 1$ a zero $\beta + i\gamma_0$ ($\beta < 1$) satisfies the Landau–de la Vallée Poussin pole-zero inequality $\frac{a_1}{\sigma - \beta} \le \frac{a_0}{\sigma - 1} + S_{\mathrm{pos}} M_{\log}$, then
     $$1 - \beta \;\ge\; \frac{W(P)}{M_{\log}}, \qquad W(P) \;=\; \frac{(a_1 - a_0)^2}{2(a_1 + a_0)S_{\mathrm{pos}}} \;>\; 0,$$
     with strict width hierarchy $W(P_2) = \frac{1}{70} < W(P_4) = \frac{4225}{156638} < W(P_6) = \frac{2883}{104144}$.
- **`RH-09` (Weil Explicit-Formula Symmetric Spectral Pairing over $\mathbb{C}$ and `Int`)**:
  Defines `weilExplicitPairComplex (z1 z2 : ℂ) : ℝ := (z1 * starRingEnd ℂ z2 + z2 * starRingEnd ℂ z1).re` (and `weilExplicitPairReal` over `Int`). Proves `rh_09_mathlib_weil_explicit_pair_positivity_and_offline_witness`: on the critical line where $\rho = 1 - \bar{\rho}$ ($z_1 = z_2 = z$), `weilExplicitPairComplex z z = 2 * Complex.normSq z ≥ 0` for all $z \in \mathbb{C}$, whereas when $\rho \ne 1 - \bar{\rho}$ the opposite-phase test witness $(z_1, z_2) = (1, -1)$ yields `weilExplicitPairComplex 1 (-1) = -2 < 0`.

### 2. Formal Counterexamples to Symmetry-Only Shortcut Lemmas (`RH-03`, `RH-04`, `RH-05` — REFUTED BY COUNTEREXAMPLE)
- **`RH-03`**: `symmetricCounterexampleG (s : ℂ) : ℂ := 16 * s^2 - 16 * s + 3` satisfies `G(1 - s) = G(s)` and critical-line realness, yet vanishes off the critical line at $s = 3/4$.
- **`RH-04`**: `symSquareRealPart (1/2 + I) = -3/2 < 0` on the critical line.
- **`RH-05`**: `Nat.divisors 5040` divisor sum $\sigma(5040) = 19344$ satisfies $\frac{19344}{5040} = \frac{403}{105} > \frac{191}{50} > \exp(\texttt{Real.eulerMascheroniConstant})\log\log(5040)$.

---

## Quickstart

### Option A: Verify the Full `Mathlib` Formalization (`lean/RiemannHypothesisMathlib.lean`)
```bash
lake exe cache get
lake env lean lean/RiemannHypothesisMathlib.lean
```

### Option B: Verify the Zero-Dependency Core Formalization (`lean/RiemannHypothesisAdjudication.lean`)
```bash
lean lean/RiemannHypothesisAdjudication.lean
```

### Compile the LaTeX Manuscript
```bash
pdflatex latex/riemann_hypothesis_adjudication.tex
```

---

## Summary Table

| ID | Formalized Statement / Candidate Shortcut Lemma | Verdict | Mathlib Theorem(s) (`RiemannHypothesisMathlib.lean`) | Core Theorem(s) (`RiemannHypothesisAdjudication.lean`) |
| :--- | :--- | :--- | :--- | :--- |
| `RH-01` | **Li–Bombieri Conformal Unit-Disk Equivalence** ($\leftrightarrow$ `RiemannHypothesis`) | **PROVEN** | `rh_01_liNormMargin_eq_two_re_sub_one`, `rh_01_liNormMargin_antisymm`, `rh_01_liNormMargin_product_sos`, `rh_01_unit_disk_iff_critical_line`, `rh_01_mathlib_riemannHypothesis_iff_li_unit_disk` | `rh_01_li_margins_antisymmetric`, `rh_01_both_in_unit_disk_forces_zero_margin`, `rh_01_li_bombieri_unit_disk_equivalence`, `rh_01_li_margin_product_sos` |
| `RH-02` | **Completed $\xi(s)$ 4-Fold Zero Orbit Variance Collapse** ($\leftrightarrow$ `RiemannHypothesis`) | **PROVEN** | `rh_02_xiOrbitRealSum_invariant`, `rh_02_xiOrbitVariance_sos_and_collapse`, `rh_02_mathlib_riemannHypothesis_iff_zero_orbit_variance` | `rh_02_xi_quadruple_real_sum_invariant`, `rh_02_xi_quadruple_critical_line_collapse` |
| `RH-03` | **Shortcut Lemma**: $G(1-s)=G(s)$ + realness on $\operatorname{Re}(s)=\frac{1}{2}$ prevents off-line zeros | **REFUTED** | `rh_03_functional_equation_and_real_critical_line_refuted` | `rh_03_functional_equation_alone_refuted` |
| `RH-04` | **Shortcut Lemma**: Universal non-negativity of $\operatorname{Re}(\rho^2 + (1-\bar{\rho})^2)$ | **REFUTED** | `rh_04_symSquareRealPart_expansion`, `rh_04_symSquareRealPart_refuted_on_critical_line` | `rh_04_symmetric_square_real_part_refuted` |
| `RH-05` | **Shortcut Lemma**: Unqualified Robin divisor-sum bound without $n > 5040$ ($\frac{19344}{5040}=\frac{403}{105}>\frac{191}{50}$) | **REFUTED** | `rh_05_robin_5040_divisor_sum_and_threshold` | `rh_05_robin_5040_threshold_necessity` |
| `RH-06` | **Conjugate-Pair Factor Positivity**: $((s-\rho)(s-\bar{\rho})) = (s-\operatorname{Re}\rho)^2 + (\operatorname{Im}\rho)^2 \ge 0$ | **PROVEN** | `rh_06_hadamardConjugatePair_real_and_pos` | `rh_06_hadamard_conjugate_pair_positivity`, `rh_06_hadamard_conjugate_pair_strictly_pos_of_imag_nz` |
| `RH-07` | **Unconditional `Real.eulerMascheroniConstant` & Robin $n=5040$ Bound**: $\gamma < \frac{28861}{50000}$ & $e^{\gamma}\log\log 5040 < \frac{191}{50} < \frac{19344}{5040}$ | **PROVEN** | `rh_07_unconditional_log_and_robin_5040_bounds`, `rh_07_tight_191_div_50`, `eulerMascheroniConstant_lt_28861_div_50000`, `rh_07_eulerMascheroni_robin_5040_unconditional` | `rh_07_transcendental_bracket_rational_certificate`, `rh_07_taylor_exp_log_5040_certificate`, `rh_07_euler_maclaurin_n8_rational_certificate` |
| `RH-08` | **Degree-4 & Degree-6 Fejér–Kondratiev Cosine Polynomials & Analytic Zero-Free Region Deduction**: $1 - \beta \ge W(P)/M_{\log}$ ($W(P_2) < W(P_4) < W(P_6)$) | **PROVEN** | `rh_08_kondratiev_deg4_trig_poly_pos_and_sharper`, `rh_08_analytic_zero_free_region_from_trig_poly`, `rh_08_kondratiev_deg6_trig_poly_pos_and_sharper` | `rh_08_kondratiev_chebyshev_nonneg`, `rh_08_kondratiev_sharper_than_dlvp`, `rh_08_kondratiev_deg4_trig_certificate`, `rh_08_kondratiev_deg6_chebyshev_nonneg`, `rh_08_zero_free_width_hierarchy_certificate` |
| `RH-09` | **Weil Explicit-Formula Symmetric Spectral Pairing**: On-line positivity $2|z|^2 \ge 0$ vs off-line negativity witness $-2 < 0$ | **PROVEN** | `rh_09_mathlib_weil_explicit_pair_positivity_and_offline_witness` | `rh_09_weil_on_line_positivity`, `rh_09_weil_off_line_negativity_witness`, `rh_09_weil_polarization_identity` |

---

## Modular Distillation of `lsernau/grh-lean` (`grh-compact/`, Stages 1–13: `99` Kernel-Checked Theorems)

In addition to `RH-01`..`RH-09`, this repository now includes a **13-stage, 99-theorem Lean 4.15.0 + Mathlib distillation** (`2,686` lines, zero `sorry`, zero custom axioms, depending only on `[propext, Classical.choice, Quot.sound]`) of the proof spine and quantitative/linear-algebraic cores of [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (`grh-compact/`, 794 `.lean` files / 113,621 lines — Levent Alpöge & Claude's formal proof of GRH/RH, compressed by Luke Sernau), bridging half-plane non-vanishing directly into `RH-01` and `RH-02`:

- **Master Research Monograph:** [`docs/grh-translation/RH_GRH_SIMPLIFIED_MASTER_MONOGRAPH.md`](./docs/grh-translation/RH_GRH_SIMPLIFIED_MASTER_MONOGRAPH.md)
- **Deterministic 0-LLM Dependency DAG:** [`docs/grh-translation/RH-COMPACT-SPINE-DAG.json`](./docs/grh-translation/RH-COMPACT-SPINE-DAG.json) (mapping all 13 stages onto the 794 upstream files)
- **13 Verified Lean 4.15.0 Modules (`lean/Stage1AnalyticReduction.lean` .. `lean/Stage13Box9FitTwists.lean`):**
  - **Stages 1–4 (Proof Spine — 31 theorems):** Pillar 0 analytic reduction & `GRH → RH → RH-01 & RH-02` (`Stage1AnalyticReduction.lean`), Endgame covolume squeeze `star_inequality` & $1/m$ window saving (`Stage2EndgameSqueeze.lean`), Pillars A & B greedy covering `exists_few_translates` & gain/loss rescaling (`Stage3ShortAndEnough.lean`), Pillar C `HeightLe` product-formula calculus & Theorem C discharge (`Stage4LongForms.lean`).
  - **Stages 5–7 (Tier 1 Classical Analytic Cores — 18 theorems):** Concrete $\mathbb{Q}$ `log_product_formula`, Behrend sphere/convexity/base-$B$ injectivity & class-group pigeonhole (`Stage5Box3Elementary.lean`), `windowKernel` thirds-bounds & Polar Landau density positivity (`Stage6Box1LandauWindow.lean`), divisor bound $d(r) \le 2\sqrt{r}$, harmonic bound, Pólya–Vinogradov sieving & Jutila three-lines/Markov zero-density counting (`Stage7Box2PolyaJutila.lean`).
  - **Stages 8–13 (Linear-Algebraic & Arithmetic Cores of the 6 Automorphic Boxes — 50 theorems):** Gram-determinant & compressed-operator core (`Stage8GramDeterminantCore.lean`), Seesaw unfolding & cover-multiplicity bounds (`Stage9Box4SeesawUnfolding.lean`), real-valued `gain`/`loss`/`allowedLoss = 3·loss` divisibility & jet bookkeeping (`Stage10Box5LocalStatement.lean`), second-moment-to-spread conversion (`Stage11Box6FillingSpread.lean`), chain volume factorization & exact `(T / d) / c` route-cost induction (`Stage12RowVolumeCrudeRows.lean`), and prime-budget / Selmer denominator aggregation (`Stage13Box9FitTwists.lean`).
- **Lean `v4.35.0` Unconditional Bridge (Path A):** [`bridge-v435/OurResearchBridge.lean`](./bridge-v435/OurResearchBridge.lean) — a standalone thin bridge importing `Main` from `lsernau/grh-lean` (`grh-compact/`) to prove `RH-01` and `RH-02` unconditionally with zero black boxes on Lean `v4.35.0` (kept outside `lakefile.toml` so this repo stays 100% Lean `v4.15.0`-compatible). Lean 4.35.0 compiled both bridge theorems against the pinned upstream RH proof and reported exactly `propext`, `Classical.choice`, and `Quot.sound` for each. [Verification log](https://github.com/chainsyncstore/lean4-zeta-adjudicator/actions/runs/46155144826/job/141010044926#step:5:1)

### Honest Scope & Attribution
- **Upstream Credit:** The full unconditional formal proof of GRH and RH is due to **Levent Alpöge (with Claude)**, compressed in [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) by **Luke Sernau**.
- **Honest Boundary:** This Lean `v4.15.0` repository does **not** independently re-prove `RiemannHypothesis` or `GRH` unconditionally. Stages 1–13 kernel-check the algebraic, combinatorial, linear-algebraic, and quantitative analytic cores (`99` theorems) while cleanly isolating the 6 deep automorphic/adelic/Selmer existence theorems (`Data.seesaw`, `weylNormSq_Bmu_le`, `ramifiedColumns_fill_rows`, `volume_iota_eq_prod_liftVolume`, `crude_rows`, `exists_isFitFamily`) and Mathlib `v4.35`-specific complex-measure glue (`complexMGF`, `HadamardThreeLines`, `LSeriesHasSum_mul_vonMangoldt`), which remain upstream in `lsernau/grh-lean` (`grh-compact/`). Each stage's exposition in [`docs/grh-translation/`](./docs/grh-translation/) documents its exact boundary.

---

## Certified Nontrivial Zero Localization (`RH-10`, `RH-11`, `RH-12`: `19` Kernel-Checked Theorems)

Two modular Lean 4.15.0 + Mathlib files provide an unconditional framework for **locating** the nontrivial zeros $\rho_k = \frac{1}{2} + i\gamma_k$ of `riemannZeta` via sign changes along the critical line (zero `sorry`, zero custom axioms, `[propext, Classical.choice, Quot.sound]`):

- **Exposition:** [`docs/RH_10_11_12_ZERO_LOCATOR.md`](./docs/RH_10_11_12_ZERO_LOCATOR.md)
- **[`lean/ZetaZeroLocator.lean`](./lean/ZetaZeroLocator.lean) (`RH-10` — 9 theorems):**
  - Proves `completedRiemannZeta (criticalPoint t) = 0 ↔ riemannZeta (criticalPoint t) = 0` (`rh_10b_completedZeta_zero_iff_riemannZeta_zero`).
  - Proves **unconditional Schwarz reflection** `completedRiemannZeta (star s) = star (completedRiemannZeta s)` for all $s \in \mathbb{C}$ (`rh_10d_completedRiemannZeta_conj`) via the Dirichlet series + `Complex.Gamma_conj` on $\operatorname{Re} s > 1$ and analytic continuation of `completedRiemannZeta₀`.
  - Deduces **unconditional critical-line realness** `(completedRiemannZeta (criticalPoint t)).im = 0` (`rh_10d_completedRiemannZeta_real_on_critical_line`), global continuity on $\mathbb{R}$ (`rh_10e`), the **unconditional IVT zero locator** `rh_10f_ivt_zero_locator` (no realness hypothesis required), and the Hardy $Z$-function locator `rh_10g_hardyZ_sign_change_implies_zero`.
- **[`lean/ZetaZeroBrackets.lean`](./lean/ZetaZeroBrackets.lean) (`RH-11`, `RH-12` — 10 theorems):**
  - Proves the exact Riemann–Siegel to Riemann–von Mangoldt identity $\vartheta_{\mathrm{approx}}(T)/\pi + 1 = N_{\mathrm{main}}(T)$ (`rh_11a`), strict monotonicity on $[2\pi, \infty)$ (`rh_11b`), uniqueness of asymptotic Gram points (`rh_11c`), and certified existence + uniqueness brackets for the first two Gram points $g_0 \in [17, 19]$ (`rh_11d`) and $g_1 \in [23, 24]$ (`rh_11e`).
  - Proves the general interval-arithmetic sign-change certification lemma (`rh_12a`), the $N = 1$ cutoff regime $[2\pi, 8\pi)$ (`rh_12b`), and certified sign-change roots of the $N = 1$ Riemann–Siegel main sum $2\cos(\vartheta_{\mathrm{approx}}(t))$ on $[14, 15]$ (`rh_12c`), $[20, 22]$ (`rh_12d`), and $[24, 26]$ (`rh_12e`).
- **Honest Scope:** `RH-10` operates directly and unconditionally on Mathlib's `riemannZeta` / `completedRiemannZeta`. The five numerical bracket theorems (`rh_11d`, `rh_11e`, `rh_12c`, `rh_12d`, `rh_12e`) take $3.1415 < \pi < 3.1416$ as explicit hypotheses (discharged by Mathlib's `Real.pi_gt_d4`/`Real.pi_lt_d4`), and `rh_12c`..`rh_12e` certify sign changes of the asymptotic $N = 1$ main sum $2\cos(\vartheta_{\mathrm{approx}}(t))$ (noting $8\pi \approx 25.1327 \in [24, 26]$ shifts the true third zero $\gamma_3 \approx 25.0109$ relative to the $N = 1$ root near $25.49$); upgrading them to zeros of `riemannZeta` itself requires plugging an explicit Riemann–Siegel remainder bound into `rh_12a` + `rh_10g`.
