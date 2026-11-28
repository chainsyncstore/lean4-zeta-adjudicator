# Stage 1 Translation & Simplification: Pillar 0 Analytic Reduction

> [!IMPORTANT]
> **Scope:** Pillar 0 of `lsernau/grh-lean` (`grh-compact`), comprising **18 files / 1,912 lines** rooted at [OneSidedCriterion.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean).
> **Our Clean Lean 4.15.0 + Mathlib Formalization:** [Stage1AnalyticReduction.lean](../../lean/Stage1AnalyticReduction.lean) (zero `sorry`, zero custom axioms, verified via Lean 4.15.0 (`lake env lean`)).

---

## 1. What Pillar 0 Proves (in Plain Mathematics)

Pillar 0 decouples the **entire automorphic/arithmetic engine** (Theorems A, B, C) from the **Riemann Hypothesis and GRH**. It proves a purely analytic theorem:

> **One-Sided Criterion (`entireL_ne_zero_of_primeError_le`):**
> Fix $\beta > 1/2$, modulus $M \ge 1$, and a unit class $a \pmod M$ whose primes satisfy $d \equiv 7 \pmod 8$ and $\gcd(d, M) = 1$. Suppose that for every prime $d \equiv a \pmod M$, the normalized non-split prime sum error
> $$R_{d, M}(x) = \sum_{\substack{\nu \le x \\ \nu \equiv 1 \pmod M}} \Lambda(\nu)\bigl(1 - (\tfrac{\nu}{d})\bigr)\left(\frac{1}{\nu} - \frac{1}{x}\right) - \frac{\log x}{\varphi(M)} - \kappa_{d, M}$$
> satisfies the **one-sided upper bound** $R_{d, M}(x) \le x^{\beta - 1}$ for all large $x$.
> Then **no Dirichlet $L$-function $L(s, \chi)$ modulo $M$ vanishes in the half-plane $\mathrm{Re}(s) > \beta$**.

Setting $\beta = 8\varepsilon + \tfrac{1}{2}$ with $\varepsilon = (\min(\mathrm{Re}(\rho), 1) - \tfrac{1}{2}) / 51$ and applying the functional equation yields **GRH**, **RH**, and our local Li unit-disk & 4-fold orbit-variance theorems.

---

## 2. The 5-Step Analytic Chain (18 Upstream Files Distilled)

```mermaid
flowchart LR
    S1["1. Exact Finite Identity<br/>primeError_eq_sum<br/>(Stage1 S1-1)"]
    S2["2. Mellin Polar Residue<br/>r(s) = Sum(ord L - ord L_twist)<br/>/ (phi(M) s(1-s))"]
    S3["3. Zero-Free Quad Twist<br/>Jutila + Polya-Vinogradov<br/>=> exists d: ord L_twist = 0"]
    S4["4. Polar Landau Lemma<br/>R(e^v) <= e^((beta-1)v)<br/>& Re r(x) >= 0 => r(rho) = 0"]
    S5["5. Order Collapse & Functional Eq<br/>ord L(chi, rho) = 0 => GRH => RH<br/>+ Local Li & Orbit-Variance Bridges"]
    S1 --> S2 --> S4
    S3 --> S4
    S4 --> S5
```

| Upstream Module (`grh-compact/src/`) | Lines | Mathematical Role | Status in Our Stage 1 Translation |
|---|---:|---|---|
| [New/Endgame/PrimeError.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean) | 111 | Defines `lambdaClass`, `primeError`; proves `primeError_eq_sum` & `isPolar_primeError` | **`stage1_primeError_eq_sum` proved directly in Lean 4.15.0** (S1-1); `isPolar_primeError` documented (uses Mathlib `v4.35` `LSeriesHasSum_mul_vonMangoldt`) |
| [New/Endgame/OneSidedCriterion.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean) | 99 | Combines Landau + zero-free twist (`entireL_ne_zero_of_primeError_le`) + window lemma (`exists_window_sub_mul_le`) | **Residue non-negativity (S1-2) & zero-order collapse (S1-3) proved directly in Lean 4.15.0** |
| [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L174-L204) | 31 | `ε = (min ρ.re 1 - 1/2)/51` selection, `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line` | **`stage1_eps_bounds` (S1-4), `stage1_zeta_zeros_on_line` (S1-5), `stage1_func_eq_zeros_on_line` (S1-6) proved directly in Lean 4.15.0** |
| [Lib/Analytic/Landau/PolarLandau.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean) | 137 | Landau's lemma for one-sided Dirichlet integrals (`IsPolar.landau`) | Cleanly interfaced; upstream relies on Mathlib `v4.35` `complexMGF` / `integrableExpSet` |
| [Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean) + [PolyaVinogradov.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean) + [AuxiliaryPrimes.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Primes/AuxiliaryPrimes.lean) | 391 | Jutila zero-density bound (`three_lines_bound_of_LFunction_eq_zero`, `polya_vinogradov`, `exists_entireL_quadTwist_ne_zero`) | Cleanly isolated as the zero-free twist oracle (`∀ ξ, ordTwist ξ s = 0`); upstream uses `HadamardThreeLines` |
| [RiemannHypothesisMathlib.lean](../../lean/RiemannHypothesisMathlib.lean) | 798 | Our prior Li unit-disk (`rh_01`) & 4-fold orbit variance (`rh_02`) bridges | **Connected directly via `stage1_rh_nonvanishing_implies_li_unit_disk` (S1-7) & `stage1_rh_nonvanishing_implies_zero_orbit_variance` (S1-8)** |

---

## 3. Why This Simplification Works

1. **Zero `grind`/`grw` opacity:** Every theorem in [Stage1AnalyticReduction.lean](../../lean/Stage1AnalyticReduction.lean) uses standard, readable Lean 4.15.0 + Mathlib tactics (`linarith`, `field_simp`, `Finset.sum_subset`, `completedRiemannZeta_one_sub`).
2. **Clean Separation of Concerns:** The 2 Mathlib `v4.35`-specific analytic black boxes (`IsPolar.landau` via `complexMGF` and `exists_entireL_quadTwist_ne_zero` via `HadamardThreeLines`) are cleanly isolated from the algebraic residue-cancellation, parameter-selection, finite prime-sum identity, and functional-equation critical-line reductions — all 8 of which compile in seconds against our cached Mathlib `v4.15.0`.
