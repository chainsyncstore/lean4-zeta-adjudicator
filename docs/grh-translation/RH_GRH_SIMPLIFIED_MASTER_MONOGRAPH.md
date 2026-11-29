# A Modular Simplification & Lean 4 Translation of the Alpöge–Claude Proof of the Riemann and Generalized Riemann Hypotheses

**Workspace:** `lean/` (Lean `v4.15.0` + Mathlib `v4.15.0`)  
**Upstream Reference:** `lsernau/grh-lean` (`grh-compact/`, `794` `.lean` files, `113,621` lines, `9,128` declarations, 100% reachable from `src/Main.lean`)  
**Verification:** All 13 Lean 4.15.0 modules compile cleanly with `lake env lean` (zero `sorry`, `[propext, Classical.choice, Quot.sound]`); see [RH-COMPACT-SPINE-DAG.json](./RH-COMPACT-SPINE-DAG.json).

---

## Abstract

We present a structured, human-readable, and machine-checked distillation of the formal proof of the Generalized Riemann Hypothesis (GRH) and Riemann Hypothesis (RH) in `lsernau/grh-lean` (`grh-compact/`), bridging it directly to our prior Mathlib formalization of the Li unit-disk criterion and 4-fold Riemann $\Xi$-orbit variance ([RiemannHypothesisMathlib.lean](../../lean/RiemannHypothesisMathlib.lean)).

Using deterministic static import-graph analysis and reproducible Lean 4.15.0 verification (`lake env lean`), we decompose the 113,621-line compact proof into **13 modular Lean 4.15.0 libraries** comprising **99 kernel-checked theorems** (`2,698` total lines, `0` `sorry`, `0` custom axioms, depending exclusively on `[propext, Classical.choice, Quot.sound]`). Every stage has passed an independent read-only audit. Crucially, we maintain a strict, transparent boundary between (i) the algebraic, combinatorial, linear-algebraic, and quantitative analytic engines proved completely from scratch in Lean `v4.15.0`, and (ii) the deep automorphic, adelic, and Selmer-group existence theorems that remain upstream in `grh-compact/src/`.

---

## 1. Macro-Architecture of `grh-compact/`

Deterministic import-graph analysis ([RH-COMPACT-SPINE-DAG.json](./RH-COMPACT-SPINE-DAG.json)) reveals that the upstream compact proof splits cleanly into three layers:

| Layer | Files | Total Lines | Share | Role |
|---|---:|---:|---:|---|
| Top-level Statements & Entry (`Statements.lean`, `Main.lean`) | 2 | 31 | 0.03% | Mathlib-only statements + 5-theorem assembly |
| Novel Proof Spine (`src/New/`) | 219 | 35,167 | 30.95% | The RH/GRH proof (Pillar 0 + Theorems A, B, C) |
| Background Library (`src/Lib/`) | 573 | 78,423 | 69.02% | Mathlib-missing infrastructure (Weil, Shimura, Adelic, CFT, $p$-adic Hodge, Galois reps, Discrete Series, Siegel–Weil) |
| **Total (`grh-compact/src/`)** | **794** | **113,621** | **100.00%** | **100% reachable from `Main.lean`** |

At the top of the spine lies a single **two-sided covolume squeeze** on an $m$-fold theta-lift chain $\Theta_\vartheta$ ($m \in [\sqrt{x}, 2\sqrt{x}]$) acting on a $d$-dimensional space of cusp forms ("rows") on an indefinite unitary group $U(r)$:

$$d\bigl(h_{\mathrm{main}} - 3L\bigr) \;\underbrace{\le}_{\text{Theorem C}}\; V + 2\delta \;\underbrace{\le}_{\text{Theorems A \& B}}\; d\Bigl(h_{\mathrm{main}} - m\cdot\mathrm{rem} + L + 4x^{99} + 10\log(1+b^2)\,\mathcal{B}\Bigr)$$

Dividing by $d > 0$ cancels $h_{\mathrm{main}} = m k \mathsf{U}$ identically to yield the **Main Inequality $(\star)$**, $m \cdot \mathrm{rem} \le (\log b)^2 \mathcal{B}$. Shifting the secondary scale $x_1$ into a Pillar 0 window $[t, t^2]$ divides through by $m \approx \sqrt{x}$, yielding the one-sided non-split prime-sum bound $R_{N_0}(x) \le x^{8\varepsilon - 1/2}$. By Pillar 0's polar Landau lemma and Jutila's zero-free quadratic twist, this forces $L(s, \chi) \neq 0$ for $\mathrm{Re}(s) > 1/2$, whence the functional equation forces all non-trivial zeros onto $\mathrm{Re}(s) = 1/2$.

```mermaid
flowchart TD
    S5["Stage 5 (Box #3)<br/>Product Formula, Behrend, Class-Group"]
    S6["Stage 6 (Box #1)<br/>Window Shift & Polar Landau"]
    S7["Stage 7 (Box #2)<br/>Polya-Vinogradov & Jutila Zero-Density"]
    S9["Stage 9 (Box #4)<br/>Seesaw Unfolding"]
    S10["Stage 10 (Box #5)<br/>Local Divisibility & Jet Norms"]
    S11["Stage 11 (Box #6)<br/>Filling & Petersson Spread"]
    S8["Stage 8 (Boxes #7/#8)<br/>Gram Determinants"]
    S12["Stage 12 (Boxes #7/#8 rest)<br/>Row Volume & Route Cost"]
    S13["Stage 13 (Box #9)<br/>Fit Twists & Prime Budgets"]

    S3["Stage 3 (Pillars A & B)<br/>Short Forms & Greedy Covering"]
    S4["Stage 4 (Pillar C)<br/>HeightLe Product Formula -> Theorem C"]
    S2["Stage 2 (Endgame Squeeze)<br/>CovolumeSqueezeData -> star_inequality -> 1/m Saving"]
    S1["Stage 1 (Pillar 0)<br/>One-Sided Criterion -> GRH -> RH"]
    LOC["Local Research Bridge<br/>RiemannHypothesisMathlib.lean (rh_01..rh_06)"]

    S9 --> S3
    S10 --> S3
    S11 --> S3
    S5 --> S4
    S8 --> S4
    S12 --> S4
    S13 --> S4
    S3 --> S2
    S4 --> S2
    S6 --> S2
    S2 --> S1
    S6 --> S1
    S7 --> S1
    S1 --> LOC
```

---

## 2. Complete 13-Stage Verified Inventory (`99 / 99` Theorems)

Every module below is registered in [lakefile.toml](../../lakefile.toml), kernel-checked with `exitCode: 0`, and restricted to `[propext, Classical.choice, Quot.sound]`:

| Stage | Target / Box | Lean 4.15.0 Module | Theorems | Lines | Core Verified Mathematics |
|---:|---|---|---:|---:|---|
| **1** | Pillar 0 | [Stage1AnalyticReduction.lean](../../lean/Stage1AnalyticReduction.lean) | 8 | 304 | `primeError_eq_sum`, residue non-negativity & zero-order collapse, $\varepsilon = 1/51$ selection, `GRH → RH → rh_01 & rh_02` |
| **2** | Endgame | [Stage2EndgameSqueeze.lean](../../lean/Stage2EndgameSqueeze.lean) | 7 | 236 | `CovolumeSqueezeData`, `heightPerRow_le` level-prime cancellation, `star_inequality`, window-shift $1/m$ saving |
| **3** | Pillars A & B | [Stage3ShortAndEnough.lean](../../lean/Stage3ShortAndEnough.lean) | 7 | 250 | `exists_few_translates` greedy covering potential ($\psi(r) = 5d\log(1+r/(d\eta))$), gain/loss rescaling, discharging `thmA_covolume`, `thmAB_index`, `thmB_spanning` |
| **4** | Pillar C | [Stage4LongForms.lean](../../lean/Stage4LongForms.lean) | 9 | 249 | Abstract `HeightLe` calculus (`mono`, `one`, `mul`, `prod`, `pow`, `nonneg`), lift-volume factorization, crude-row completion, discharging `thmC_long` |
| **5** | Tier 1 Box #3 | [Stage5Box3Elementary.lean](../../lean/Stage5Box3Elementary.lean) | 6 | 354 | Concrete $\mathbb{Q}$ `log_product_formula`, Behrend sphere pigeonhole, strict convexity, base-$B$ injectivity, class-group pigeonhole |
| **6** | Tier 1 Box #1 | [Stage6Box1LandauWindow.lean](../../lean/Stage6Box1LandauWindow.lean) | 6 | 253 | `windowKernel` pointwise non-negativity, 3-thirds moment bounds, window contradiction, Landau density global non-negativity & residue sign collapse |
| **7** | Tier 1 Box #2 | [Stage7Box2PolyaJutila.lean](../../lean/Stage7Box2PolyaJutila.lean) | 6 | 246 | $d(r) \le 2\sqrt{r}$, harmonic sum $\le 1 + \log M$, Pólya–Vinogradov sieve & paired sum, Jutila three-lines saving ($4\eta - 6\eta = -2\eta$) & $O(x^{1-\eta/2})$ zero-density count |
| **8** | Boxes #7/#8 | [Stage8GramDeterminantCore.lean](../../lean/Stage8GramDeterminantCore.lean) | 9 | 182 | Matrix/Gram determinant identities, `det_compressedGramOp`, `adjoint_comp_eq_conj_smul`, and `one_determinant` height assembly |
| **9** | Box #4 | [Stage9Box4SeesawUnfolding.lean](../../lean/Stage9Box4SeesawUnfolding.lean) | 10 | 144 | Seesaw unfolding induction, `coverMultiplicity` prime-power denominator stability, and admissible-combination size bounds (`cutBound^k`) |
| **10** | Box #5 | [Stage10Box5LocalStatement.lean](../../lean/Stage10Box5LocalStatement.lean) | 10 | 128 | Real-valued `gain`/`loss`/`allowedLoss = 3·loss` divisibility threshold, Hecke-transfer jet-piece bookkeeping, and archimedean norm budget |
| **11** | Box #6 | [Stage11Box6FillingSpread.lean](../../lean/Stage11Box6FillingSpread.lean) | 7 | 124 | Second-moment-to-spread (`IsSpread`) conversion and `finrank_rows_ne_zero` non-degeneracy |
| **12** | Boxes #7/#8 rest | [Stage12RowVolumeCrudeRows.lean](../../lean/Stage12RowVolumeCrudeRows.lean) | 7 | 98 | `det (uᴴ * u) = a^n det S`, chain volume factorization, $2j^2$ route-cost induction, exact `(T / d) / c = T / (d * c)` divisor composition, clearing-integer log bound |
| **13** | Box #9 | [Stage13Box9FitTwists.lean](../../lean/Stage13Box9FitTwists.lean) | 7 | 112 | Prime-budget summation (`∑ padicValNat l a * log l ≤ log⁺ a`) and Selmer/congruence denominator aggregation |
| **Total** | **13 Stages** | **13 Verified Lean 4.15.0 Modules** | **99** | **2,686** | **(`2,698` via `split('\n')` in DAG JSON) — Zero `sorry`, 100% standard axioms** |

---

## 3. Bridge to Our Prior RH Research (`RiemannHypothesisMathlib.lean`)

In [RiemannHypothesisMathlib.lean](../../lean/RiemannHypothesisMathlib.lean), we previously established two exact equivalences with Mathlib's official `RiemannHypothesis` alongside analytic counterexamples, Euler–Maclaurin/Robin bounds, Fejér–Kondratiev zero-free region deductions, and Weil spectral-pairing witnesses (`rh_03`–`rh_09`):
- **Li Unit-Disk Equivalence (`rh_01`):** `RiemannHypothesis ↔ ∀ s` non-trivial zero of $\zeta$, $0 \le \mathrm{liNormMargin}(s) \wedge 0 \le \mathrm{liNormMargin}(1 - \bar s)$.
- **4-Fold $\Xi$-Orbit Variance Collapse (`rh_02`):** `RiemannHypothesis ↔ ∀ s` non-trivial zero of $\zeta$, $\mathrm{xiOrbitVariance}(s) = 0$.

Stage 1 (`stage1_rh_nonvanishing_implies_li_unit_disk` and `stage1_rh_nonvanishing_implies_zero_orbit_variance`) connects the Alpöge–Claude half-plane non-vanishing theorem directly into both `rh_01` and `rh_02`.

As a companion extension for **locating** the nontrivial zeros along the critical line (`RH-10`–`RH-12`, `19` kernel-checked theorems), see [RH_10_11_12_ZERO_LOCATOR.md](../RH_10_11_12_ZERO_LOCATOR.md), [ZetaZeroLocator.lean](../../lean/ZetaZeroLocator.lean), and [ZetaZeroBrackets.lean](../../lean/ZetaZeroBrackets.lean).

---

## 4. Honest Boundary: What Is Proved Here vs. Upstream-Only

A rigorous simplification must state its exact boundary without overclaiming:

1. **Proved unconditionally in our Lean 4.15.0 workspace (`99` theorems, `2,698` lines):**
   - The entire algebraic, combinatorial, linear-algebraic, and quantitative-inequality spine across all 13 stages — including the exact finite prime-sum identity, residue-cancellation collapse, functional-equation critical-line reductions, `star_inequality` covolume squeeze, `exists_few_translates` greedy covering, `HeightLe` calculus, concrete $\mathbb{Q}$ product formula, Behrend sphere/convexity/base-$B$ lemmas, class-group pigeonhole, window-shift thirds-bounds, Landau density positivity, Pólya–Vinogradov sieving & harmonic bounds, Jutila three-lines/Markov zero-density counting, Gram-determinant factorization, seesaw/divisibility/spread/route-cost/budget bookkeeping.
2. **Remaining upstream in `grh-compact/src/` (Lean `v4.35.0`, `113,621` lines):**
   - **Complex/Measure Glue in Tier 1:** Mathlib `v4.35` `complexMGF` / `integrableExpSet` (`PolarLandau.lean`), `LSeriesHasSum_mul_vonMangoldt` (`PrimeError.lean`), `HadamardThreeLines` (`ZeroFreeTwist.lean`), Gauss-sum DFT (`PolyaVinogradov.lean`), and weak Siegel–Walfisz (`AuxiliaryPrimes.lean`).
   - **The 6 Deep Automorphic/Arithmetic Existence Theorems (`src/New/` + `78,423` lines of `src/Lib/`):**
     - **Box #4:** `Data.seesaw` (Weil representations, definite/indefinite theta lifts, Bessel periods).
     - **Box #5:** `Data.weylNormSq_Bmu_le` & `Data.exists_indexDvd_Bmu_divisible` (archimedean jets, $p$-adic Hecke-transfer on unitary groups).
     - **Box #6:** `Data.ramifiedColumns_fill_rows` (Petersson second-moment bounds on discrete-series representations).
     - **Boxes #7 & #8:** `Data.volume_iota_eq_prod_liftVolume`, `heightLe_liftVolume_ratio`, `Data.crude_rows` (Siegel–Weil, Rallis inner-product formulas, grid-path seesaw exchanges).
     - **Box #9:** `exists_isFitFamily` (Galois representations of eigenforms, $p$-adic Hodge theory, crystalline lifting, patching, and Selmer-group bounds).

To obtain a **zero-black-box unconditional proof** of `rh_01` and `rh_02`, Section 5 provides the thin Lean `v4.35.0` bridge (`OurResearchBridge.lean`) and machine build guide.

---

## 5. Path A — CI-Verified Unconditional Bridge (`Lean v4.35.0`)

[`bridge-v435/OurResearchBridge.lean`](../../bridge-v435/OurResearchBridge.lean) is a standalone thin Lean `v4.35.0` bridge that imports `Main` from `lsernau/grh-lean` (`grh-compact/`, pinned to commit `72fead102f663d5c7a407964a13dc0cf9d977207`) and proves `unconditional_li_unit_disk_criterion` (`rh_01`) and `unconditional_xi_orbit_variance_collapse` (`rh_02`) directly from `Main.riemannHypothesis` with zero `sorry` and zero custom axioms.

### Continuous Integration Verification
The workflow [`.github/workflows/verify-lean435.yml`](../../.github/workflows/verify-lean435.yml) builds the pinned upstream `Main` on `ubuntu-24.04` with Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, compiles `bridge-v435/OurResearchBridge.lean`, and programmatically asserts that `#print axioms` reports exactly `{propext, Classical.choice, Quot.sound}` for both bridge theorems:

- **`main` CI run (verified `success`):** [Run `46180564756`](https://github.com/chainsyncstore/lean4-zeta-adjudicator/actions/runs/46180564756)
- **PR #1 branch CI run (verified `success`):** [Run `46155144826`](https://github.com/chainsyncstore/lean4-zeta-adjudicator/actions/runs/46155144826)

### Reproducing Locally (`Lean v4.35.0`)
```bash
git clone https://github.com/lsernau/grh-lean.git
cd grh-lean
git checkout 72fead102f663d5c7a407964a13dc0cf9d977207
cd grh-compact
lake exe cache get
lake --fail-fast build +Main:olean
cp /path/to/lean4-zeta-adjudicator/bridge-v435/OurResearchBridge.lean OurResearchBridge.lean
lake env lean -o .lake/build/lib/lean/OurResearchBridge.olean OurResearchBridge.lean
lake env lean --stdin <<'EOF'
import OurResearchBridge
#print axioms OurResearchBridge.unconditional_li_unit_disk_criterion
#print axioms OurResearchBridge.unconditional_xi_orbit_variance_collapse
EOF
```
