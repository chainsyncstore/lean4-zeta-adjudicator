# Stage 6 (Path B — Box #1 Core): Window-Shift Lemma & Polar Landau Positivity

> [!IMPORTANT]
> **Target:** **Box #1** of our Tier 1 inventory — [OneSidedCriterion.lean:73-99](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L73-L99) (`IsPolar.exists_window_sub_mul_le`) and [PolarLandau.lean:88-136](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean#L88-L136) (`IsPolar.landau`).
> **Lean 4.15.0 + Mathlib Module:** [Stage6Box1LandauWindow.lean](../../lean/Stage6Box1LandauWindow.lean) (`5` core theorems + `1` helper lemma, zero `sorry`, zero custom axioms, verified via Lean 4.15.0 (`lake env lean`)).

---

## 1. What Stage 6 Kernel-Checks in Lean 4.15.0

| Theorem in `Stage6Box1LandauWindow.lean` | Upstream Source (`grh-compact/src/`) | Mathematical Content |
|---|---|---|
| `stage6_window_aux_nonneg` (**B1-1**) | [OneSidedCriterion.lean:86-99](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L86-L99) | Proves `windowKernel R t X E E' v ≥ 0` for all $v > 0$ (both inside $[t, t^2]$ and in the two tail regimes $0 < v < t$ and $v > t^2$) |
| `stage6_window_thirds_bounds` (**B1-2**) | [OneSidedCriterion.lean:92-96](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L92-L96) | Proves all 3 positive Laplace-moment terms are each $\le \frac{1}{3}$ of `(k! / 3^(k+1)) * exp(-t)` for $k = \lceil t^2 / 9 \rceil$ |
| `stage6_window_integral_contradiction` (**B1-3**) | [OneSidedCriterion.lean:94-96](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L94-L96) | Contradiction against `0 ≤ ∫ v^k W(v) dv`, forcing $\exists u \in [t, t^2],\, E(u) - X E'(u) \le e^{-t}$ |
| `stage6_landau_density_nonneg` (**B1-4**) | [PolarLandau.lean:91-104](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean#L91-L104) | Global non-negativity of Landau's Laplace density $K e^{\beta v} - E(v) e^v \ge 0$ for all $v \ge 0$ with $K = \max(1, |C|e^{2Y})$ |
| `stage6_landau_residue_sign_collapse` (**B1-5**) | [PolarLandau.lean:120-123](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/Landau/PolarLandau.lean#L120-L123) | Real-axis sign obstruction (`(-r).re ≥ 0` and `r.re ≥ 0` $\implies$ `r.re = 0`), forcing the abscissa of convergence down to $\beta$ |

---

## 2. Honest Scoping of Remaining Measure/Analytic Glue in Box #1

All quantitative inequalities and sign-obstruction engines of both `IsPolar.exists_window_sub_mul_le` and `IsPolar.landau` are now **100% kernel-checked in Lean 4.15.0**. What remains upstream in `PolarLandau.lean` and `OneSidedCriterion.lean` is the complex-analytic & measure-theoretic glue (`complexMGF`, `integrableExpSet`, `iteratedDeriv_complexMGF`, `MeromorphicOn` identity theorem, `IsPolar.eventually_moment_le` / `summable_taylor_of_removable`, and `LSeriesHasSum_mul_vonMangoldt` in `isPolar_primeError`).
