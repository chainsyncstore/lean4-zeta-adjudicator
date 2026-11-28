# Stage 7 (Path B — Box #2 Core): Pólya–Vinogradov & Jutila Zero-Density Engine

> [!IMPORTANT]
> **Target:** **Box #2** (the final Tier-1 classical analytic box) — [PolyaVinogradov.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean) and [ZeroFreeTwist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean).
> **Lean 4.15.0 + Mathlib Module:** [Stage7Box2PolyaJutila.lean](../../lean/Stage7Box2PolyaJutila.lean) (`6` theorems, zero `sorry`, zero custom axioms, verified via Lean 4.15.0 (`lake env lean`)).

---

## 1. What Stage 7 Kernel-Checks in Lean 4.15.0

| Theorem in `Stage7Box2PolyaJutila.lean` | Upstream Source (`grh-compact/src/`) | Mathematical Content |
|---|---|---|
| `stage7_divisor_count_le_two_sqrt` (**B2-1**) | [PolyaVinogradov.lean:38-43](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean#L38-L43) | Complementary-divisor bound $d(r) \le 2\sqrt{r}$ |
| `stage7_polya_vinogradov_sieve_step` (**B2-2**) | [PolyaVinogradov.lean:36-41](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean#L36-L41) | Möbius sieving of primitive character bound $\sqrt{M}(1+\log q)$ over $d \mid r$ yields $2\sqrt{q}(1+\log q)$ |
| `stage7_harmonic_le_one_add_log` (**B2-3**) | [PolyaVinogradov.lean:52](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean#L52) | Harmonic sum bound $\sum_{k=1}^M \frac{1}{k} \le 1 + \log M$ |
| `stage7_polya_vinogradov_primitive_sum_step` (**B2-4**) | [PolyaVinogradov.lean:46-54](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean#L46-L54) | Paired reciprocal Fourier-inversion sum collapses to $\sqrt{M}(1 + \log M)$ |
| `stage7_three_lines_exponent_bound` (**B2-5**) | [ZeroFreeTwist.lean:41-69](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L41-L69) | Hadamard three-lines interpolation on $\mathrm{Re}(s) \ge \frac{1}{2} + 9\eta$ saves $4\eta - 6\eta = -2\eta$ ($C / T^{2\eta}$) |
| `stage7_jutila_zero_density_count` (**B2-6**) | [ZeroFreeTwist.lean:155-173](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L155-L173) | Markov counting with $T^2 = M x$ proves $\#S \le (2 C M^{1 - \eta/2}) x^{1 - \eta/2}$ |

---

## 2. Tier 1 Classical Analytic Core Complete!

With Stages 5, 6, and 7 complete, the quantitative engines of **all 3 Tier-1 classical analytic boxes** (Box #3 Product Formula + Behrend + Class-Group Pigeonhole, Box #1 Window-Shift + Polar Landau, Box #2 Pólya–Vinogradov + Jutila Zero-Density) are kernel-checked in Lean 4.15.0 + Mathlib (`49` theorems total across 7 modules).

### Honest Scoping of Remaining Complex/Character Glue in Box #2
What remains upstream in `PolyaVinogradov.lean`, `ZeroFreeTwist.lean`, and `AuxiliaryPrimes.lean` is the character-sum / complex-analytic glue: primitive Gauss-sum modulus `‖gaussSum χ stdAddChar‖ = √q` (DFT on `ZMod M`), Hadamard three-lines analytic interpolation (`HadamardThreeLines`), Dirichlet theta Mellin transforms (`MellinTheta.lean`), and the weak Siegel–Walfisz prime-in-a-window theorem (`AuxiliaryPrimes.lean`).
