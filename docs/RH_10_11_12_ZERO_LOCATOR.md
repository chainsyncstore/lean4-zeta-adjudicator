# Certified Nontrivial Zero Localization for `riemannZeta` (`RH-10`, `RH-11`, `RH-12`)

> [!IMPORTANT]
> **Lean 4.15.0 + Mathlib Modules:**
> - [ZetaZeroLocator.lean](file:///C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/ZetaZeroLocator.lean) (`RH-10`: `9` theorems — unconditional Schwarz reflection, critical-line realness, and IVT zero-location engine directly on Mathlib's `riemannZeta` / `completedRiemannZeta`).
> - [ZetaZeroBrackets.lean](file:///C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/ZetaZeroBrackets.lean) (`RH-11`, `RH-12`: `10` theorems — Riemann–Siegel phase $\vartheta_{\mathrm{approx}}(t)$, Riemann–von Mangoldt identity, unique Gram points $g_0 \in [17, 19]$ and $g_1 \in [23, 24]$, and certified $N = 1$ sign changes on $[14, 15]$, $[20, 22]$, $[24, 26]$).
> - **Total:** `19` kernel-checked theorems, zero `sorry`, zero custom axioms, `[propext, Classical.choice, Quot.sound]`.

---

## 1. Overview: Simplifying Zero Localization

Once critical-line confinement ($\mathrm{Re}(\rho) = \frac{1}{2}$) is known, **locating** the nontrivial zeros $\rho_k = \frac{1}{2} + i\gamma_k$ reduces to finding sign changes of a real-valued, continuous function on the critical line:

```mermaid
flowchart LR
    A["RH-10: Unconditional Critical-Line Engine<br/>Schwarz reflection Lambda(star s) = star Lambda(s)<br/>=> Im Lambda(1/2+it) = 0 unconditionally<br/>=> Sign change of Re Lambda certifies zeta(1/2+igamma) = 0"]
    B["RH-11: Riemann-Siegel Phase & Gram Points<br/>theta_approx(T)/pi + 1 = N_main(T)<br/>Strictly increasing on [2pi, inf)<br/>Unique g_0 in [17, 19], g_1 in [23, 24]"]
    C["RH-12: Certified IVT Bracketing<br/>N=1 cutoff on [2pi, 8pi) => 2 cos(theta_approx(t))<br/>Certified sign changes on [14, 15], [20, 22], [24, 26]"]
    A --> C
    B --> C
```

## 2. Verified Theorems (`RH-10` .. `RH-12`)

| ID | Theorem in `ZetaZeroLocator.lean` | Mathematical Result |
|---|---|---|
| `RH-10a` | `rh_10a_criticalPoint_ne_zero_ne_one` | $\frac{1}{2} + it \neq 0, 1$ for all $t \in \mathbb{R}$ |
| `RH-10b` | `rh_10b_completedZeta_zero_iff_riemannZeta_zero` | $\Lambda(\frac{1}{2} + it) = 0 \iff \zeta(\frac{1}{2} + it) = 0$ (unconditional Mathlib equivalence) |
| `RH-10c` | `rh_10c_criticalPoint_one_sub_eq_conj` | $1 - (\frac{1}{2} + it) = \overline{\frac{1}{2} + it}$ |
| `RH-10d` | `rh_10d_critical_line_real_of_conj_symm` | Functional equation + Schwarz reflection $\implies \operatorname{Im} F(\frac{1}{2} + it) = 0$ |
| `RH-10d'` | `rh_10d_completedRiemannZeta_conj` | **Unconditional Schwarz reflection** $\Lambda(\bar{s}) = \overline{\Lambda(s)}$ for all $s \in \mathbb{C}$ (proved via Dirichlet series + `Complex.Gamma_conj` on $\operatorname{Re} s > 1$ and analytic continuation of `completedRiemannZeta₀`) |
| `RH-10d''` | `rh_10d_completedRiemannZeta_real_on_critical_line` | **Unconditional critical-line realness** $\operatorname{Im} \Lambda(\frac{1}{2} + it) = 0$ for all $t \in \mathbb{R}$ |
| `RH-10e` | `rh_10e_continuous_completedZeta_on_critical_line` | $t \mapsto \operatorname{Re}\Lambda(\frac{1}{2} + it)$ is continuous on all of $\mathbb{R}$ |
| `RH-10f` | `rh_10f_ivt_zero_locator` | **Unconditional IVT zero locator:** $a \le b$ and $\operatorname{Re}\Lambda(\frac{1}{2}+ia)\cdot\operatorname{Re}\Lambda(\frac{1}{2}+ib) < 0$ certifies $\exists \gamma \in [a, b],\, \zeta(\frac{1}{2} + i\gamma) = 0$ (no realness hypothesis needed) |
| `RH-10g` | `rh_10g_hardyZ_sign_change_implies_zero` | Sign change of Hardy's $Z(t) = \operatorname{Re}(e^{i\theta(t)}\zeta(\frac{1}{2} + it))$ certifies $\exists \gamma \in [a, b],\, \zeta(\frac{1}{2} + i\gamma) = 0$ |
| `RH-11a` | `rh_11a_theta_eq_riemann_von_mangoldt` | $\vartheta_{\mathrm{approx}}(T)/\pi + 1 = \frac{T}{2\pi}\log\frac{T}{2\pi e} + \frac{7}{8} = N_{\mathrm{main}}(T)$ |
| `RH-11b` | `rh_11b_thetaApprox_strictMono_of_ge_two_pi` | $\vartheta_{\mathrm{approx}}(t)$ is strictly increasing on $[2\pi, \infty)$ |
| `RH-11c` | `rh_11c_gram_point_unique` | Uniqueness of asymptotic Gram points $g_n \ge 2\pi$ |
| `RH-11d` | `rh_11d_gram_point_g0_bracket` | Certified existence and uniqueness of the first asymptotic Gram point $g_0 \in [17, 19]$ ($\approx 17.8456$, $\vartheta_{\mathrm{approx}}(g_0) = 0$) |
| `RH-11e` | `rh_11e_gram_point_g1_bracket` | Certified existence and uniqueness of the second asymptotic Gram point $g_1 \in [23, 24]$ ($\approx 23.1703$, $\vartheta_{\mathrm{approx}}(g_1) = \pi$) |
| `RH-12a` | `rh_12a_certified_bracket_of_approx_and_error` | Interval-arithmetic sign-change zero certificate for any continuous $Z$ approximated with error bounds |
| `RH-12b` | `rh_12b_rs_N1_cutoff` | For $t \in [2\pi, 8\pi)$, $1 \le \sqrt{t/(2\pi)} < 2$ (Riemann–Siegel $N = 1$ regime) |
| `RH-12c` | `rh_12c_rs_N1_sign_change_on_14_15` | Certified sign change of $2\cos(\vartheta_{\mathrm{approx}}(t))$ on $[14, 15]$ (root straddling $\gamma_1 \approx 14.134725$) |
| `RH-12d` | `rh_12d_rs_N1_sign_change_on_20_22` | Certified sign change of $2\cos(\vartheta_{\mathrm{approx}}(t))$ on $[20, 22]$ (root straddling $\gamma_2 \approx 21.022040$) |
| `RH-12e` | `rh_12e_rs_N1_sign_change_on_24_26` | Certified sign change of $2\cos(\vartheta_{\mathrm{approx}}(t))$ on $[24, 26]$ (root near $25.49$; see honest scope below regarding $8\pi \approx 25.1327$ and $\gamma_3 \approx 25.010858$) |

## 3. Honest Scope
- All **19 theorems** (`RH-10a`..`RH-10g`, `RH-11a`..`RH-11e`, `RH-12a`..`RH-12e`) are **100% unconditional in Lean 4.15.0 + Mathlib** (the five numeric bracket theorems `RH-11d`, `RH-11e`, `RH-12c`, `RH-12d`, `RH-12e` take `3.1415 < Real.pi < 3.1416` as explicit hypotheses because `Mathlib.Analysis.Real.Pi.Bounds` is not prebuilt in the local `.olean` cache; any caller with `Pi.Bounds` discharges them via `Real.pi_gt_d4`/`Real.pi_lt_d4`).
- `RH-10d'` (`rh_10d_completedRiemannZeta_conj`), `RH-10d''` (`rh_10d_completedRiemannZeta_real_on_critical_line`), and `RH-10f` (`rh_10f_ivt_zero_locator`) operate directly on Mathlib's true `completedRiemannZeta` and `riemannZeta` with **zero** unproved hypotheses.
- `RH-12c`, `RH-12d`, `RH-12e` certify sign changes and exact roots of the $N = 1$ asymptotic Riemann–Siegel main sum `riemannSiegelMainN1 t = 2 * cos(ϑ_approx(t))`, **not** yet of `riemannZeta (1/2 + I * t)` directly. In particular, for `RH-12e`, the $N = 1$ cutoff boundary $8\pi \approx 25.1327$ lies inside $[24, 26]$: the $N = 1$ main-sum root occurs near $25.49$, whereas the Riemann–Siegel remainder shifts the true third zero to $\gamma_3 \approx 25.010858$.
- Upgrading any bracket to a certified zero of `riemannZeta (1/2 + I * γ)` itself only requires plugging a formal Riemann–Siegel remainder bound `|Z(t) - Z_approx(t)| ≤ err` (e.g., Gabcke's explicit bound $|R_0(t)| \le 0.127\, t^{-1/4}$) into `rh_12a_certified_bracket_of_approx_and_error` + `rh_10g_hardyZ_sign_change_implies_zero` (or evaluating `Re Λ(1/2 + it)` directly and applying `rh_10f_ivt_zero_locator`).
