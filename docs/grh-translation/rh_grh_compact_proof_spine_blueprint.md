# RH / GRH Formal Proof Architecture & Simplification Blueprint (`grh-compact`)

> [!IMPORTANT]
> Every file count, line count, theorem name, and line range in this blueprint is extracted deterministically (`0` LLM) from the local clone at `grh-compact/` (`lsernau/grh-lean`, compact edition of Levent Alpöge & Claude's Lean 4 proof of GRH/RH) and cross-checked against [RH-COMPACT-SPINE-DAG.json](./RH-COMPACT-SPINE-DAG.json).

---

## 1. Executive Summary: What Is Actually Inside `grh-compact/`?

The raw original proof (`grh/`) is **480,385 lines** across 811 `.lean` files (`grh/src/`: 803 files, 477,927 lines), while the compact edition (`grh-compact/src/`) distills the entire Lean 4 proof of GRH and RH into **113,621 total lines** (**94,837 non-blank lines excluding `--` line comments**, ~76,000 pure code lines excluding block comments, **9,128 declarations**) across **794 `.lean` files** — with **100% reachability** from [Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean) (`0` unreachable files) and only the 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Crucially, our 0-LLM DAG extraction reveals an immediate structural lever for simplification and translation:

| Layer | Files | Total Lines | Share of Codebase | Role |
|---|---:|---:|---:|---|
| **Top-level Statements & Entry** (`Statements.lean`, `Main.lean`) | 2 | 31 | 0.03% | Mathlib-only theorem statements + 5-line assembly |
| **Novel Proof Spine (`src/New/`)** | 219 | 35,167 | 30.95% | The actual RH/GRH argument (Theorems A, B, C + Reduction) |
| **Background Mathlib-Missing Library (`src/Lib/`)** | 573 | 78,423 | 69.02% | General background (Weil, Shimura, Adelic, CFT, p-adic Hodge, Galois reps, Discrete Series) |
| **Total (`grh-compact/src/`)** | **794** | **113,621** | **100.00%** | 100% reachable from `Main.lean` |

> [!TIP]
> **Key Simplification Insight:** Almost **70%** of the codebase (`78,423` lines in `src/Lib/`) is general mathematical infrastructure missing from Mathlib, while the **entire Analytic Reduction (Pillar 0)** — taking a one-sided prime-sum bound all the way to `GRH` and `RiemannHypothesis` — is a completely self-contained **18-file, 1,912-line island** (`2` files / `212` lines in `New/Endgame/`, `16` files / `1,700` lines in `src/Lib/`: 5 in `Lib/Analytic/`, 10 in `Lib/General/`, 1 in `Lib/Adelic/`).

---

## 2. The Proof Spine Architecture (One Covolume, Two Bounds)

The entire proof is a **two-sided squeeze on a single covolume** of an $m$-fold theta-lift chain $\Theta_\vartheta$ mapping cusp forms ("rows") on an indefinite unitary group $U(r)$ to algebraic forms on a definite unitary group, built from "columns" on $U(k)$ (with $r + 1 = k + m$, $m \in [\sqrt{x}, 2\sqrt{x}]$, $r \approx x^5$):

$$h_{\mathrm{main}} \;\le\; \frac{V + 2\delta}{\mathrm{rowDim}} \;\le\; h_{\mathrm{main}} - m \cdot \mathrm{remainder} + O\!\left(f a \log^5 b\right)$$

Canceling $h_{\mathrm{main}} = m k \mathsf{U}$ between the lower bound (**Theorem C**) and the upper bound (**Theorems A + B**) forces the **Main Inequality $(\star)$** (`star_inequality`), which divides by $m \approx \sqrt{x}$ to give the **square-root saving** $x^{-1/2 + 8\varepsilon}$ on the weighted non-split prime-sum error `primeError`.

```mermaid
flowchart TD
    subgraph P_Data["Data & Scales (New/Data, 7f / 1,240L)"]
        D1["exists_data (DataExist.lean:49)<br/>Behrend 3-term-free sets + Class-group pigeonhole"]
    end

    subgraph P_A["Pillar A: Upper Bound — Short Forms"]
        A1["Data.heightPerRow_le (ShortAndEnough.lean:48)<br/>Level prime N pays excess of m lifts"]
        A2["Data.short_forms — Theorem A (ShortAndEnough.lean:138)<br/>Projected Poincare series have small normSqAt & small IndexLe"]
        A1 --> A2
    end

    subgraph P_B["Pillar B: Spanning — Enough Forms"]
        B1["Data.enough_forms — Theorem B (ShortAndEnough.lean:173)<br/>Few G-translates span >= (1 - 4/b^2) * rowDim"]
    end

    subgraph P_C["Pillar C: Lower Bound — Integral Forms Are Long"]
        C1["exists_isFitFamily (New/Selmer/FitTwistsExist.lean)<br/>p-adic twists theta_iota with congruence bounds"]
        C2["heightLe_volume_ratio_sq (LongForms.lean:19)<br/>Height of z(1)^2 / z(theta)^2 via liftVolume ratios"]
        C3["heightLe_volume_rows (LongForms.lean:39)<br/>Height of z(theta) / z(1) via crude_rows & one_determinant"]
        C4["Data.integral_forms_long — Theorem C (LongForms.lean:63)<br/>Product formula HeightLe.nonneg => D(h_main - 3L) <= V + 2*delta"]
        C1 --> C2
        C1 --> C3
        C2 --> C4
        C3 --> C4
    end

    subgraph P_End["Endgame Squeeze (New/Main.lean, 204L)"]
        E1["exists_family_covolumeSq_le (LongForms.lean:78)<br/>Combines Theorems A & B"]
        E2["star_inequality (New/Main.lean:121)<br/>m * remainder <= (log b)^2 * budget"]
        E3["eventually_primeError_le_rpow (New/Main.lean:149)<br/>R_{N0}(x) <= x^(8*eps - 1/2)"]
        E1 --> E2
        C4 --> E2
        E2 --> E3
        D1 --> E3
    end

    subgraph P_0["Pillar 0: Analytic Reduction (18f / 1,912L)"]
        R1["isPolar_primeError (PrimeError.lean:69)<br/>Mellin transform poles = L-function zeros"]
        R2["IsPolar.exists_window_sub_mul_le (OneSidedCriterion.lean:73)<br/>Good second scale u in [t, t^2]"]
        R3["entireL_ne_zero_of_primeError_le (OneSidedCriterion.lean:28)<br/>Landau's lemma + zero-free quadratic twist"]
        R1 --> R2
        R1 --> R3
    end

    subgraph P_Final["Final Theorems (Main.lean, 13L)"]
        F1["New.grh (New/Main.lean:174)<br/>L(s, chi) != 0 for Re(s) > 1/2"]
        F2["riemannHypothesis (Main.lean:4)<br/>+ 4 GRH/RH variants"]
        F3["Our Local Research Bridge<br/>RiemannHypothesisMathlib.lean (rh_01..rh_06)"]
        F1 --> F2
        F2 -.-> F3
    end

    A2 --> E1
    B1 --> E1
    R2 --> E3
    E3 --> F1
    R3 --> F1
```

---

## 3. Exact Pillar-by-Pillar Codebase Breakdown (0-LLM DAG)

### 3.1 Dependency Cone Sizes (Reachable Subgraphs)

| Pillar / Entry Module | Total Files | Total Lines | `New/` Files | `New/` Lines | `Lib/` Files | `Lib/` Lines |
|---|---:|---:|---:|---:|---:|---:|
| **Pillar 0: Analytic Reduction** (`New.Endgame.OneSidedCriterion`) | **18** | **1,912** | **2** | **212** | **16** | **1,700** |
| **Data Existence** (`New.Data.DataExist`) | 209 | 28,252 | 16 | 2,612 | 193 | 25,640 |
| **Pillar A (Columns core)** (`New.Columns.LocalStatement`) | 371 | 50,741 | 64 | 10,543 | 307 | 40,198 |
| **Pillar C (Exchange / CrudeRows)** (`New.Exchange.CrudeRows`) | 423 | 58,863 | 91 | 14,550 | 332 | 44,313 |
| **Pillars A + B Combined** (`New.Endgame.ShortAndEnough`) | 710 | 102,039 | 173 | 27,659 | 537 | 74,380 |
| **Pillar C: Fit Twists / Selmer** (`New.Selmer.FitTwistsExist`) | 738 | 103,605 | 171 | 26,225 | 567 | 77,380 |
| **Full Proof** (`Main`) | **794** | **113,621** | **219** | **35,167** | **573** | **78,423** |

### 3.2 `src/New/` Folder Breakdown (Where the 35,167 Novel Lines Live)

| Folder | Files | Lines | Primary Pillar |
|---|---:|---:|---|
| `New/Filling` | 31 | 6,528 | Pillar B (Enough forms / Petersson-type filling & amplitudes) |
| `New/Exchange` | 31 | 4,289 | Pillar C (Exchange theorem, crude rows, triangle level exponents) |
| `New/Selmer` | 32 | 4,136 | Pillar C (Fit twists existence, Selmer bounds, Galois congruences) |
| `New/Rows` | 19 | 3,250 | Pillar C (Row volumes & lift-volume heights) |
| `New/Seesaw` | 21 | 3,164 | Pillar A (Seesaw identity & index types) |
| `New/RealPlace` | 18 | 3,135 | Pillar B (Archimedean / real-place estimates) |
| `New/Lift` | 8 | 1,881 | Pillar C (Crystalline / modular lifting) |
| `New/Curve` | 12 | 1,537 | Pillar A (Curve / live-sum estimates) |
| `New/Columns` | 7 | 1,383 | Pillar A (Column definitions, size estimates, local statement) |
| `New/TwistedHecke` | 8 | 1,312 | Pillar A (Twisted Hecke operators) |
| `New/Data` | 7 | 1,240 | Setup (Parameters, scales, `HasLogBound`, `DataExist`) |
| `New/DiscreteSeries` | 5 | 829 | Pillar B (Discrete series representations) |
| `New/Trace` | 4 | 485 | Pillar C / B (Good idempotent & trace) |
| `New/Endgame` | 4 | 484 | Spine (`PrimeError`, `OneSidedCriterion`, `ShortAndEnough`, `LongForms`) |
| `New/Patching`, `SiegelWeil`, `Heights`, `Main`, `Forms`, `Core`, `GaloisRep`, `Weil` | 12 | 1,514 | Glue, heights/product formula, `New/Main.lean` (204L) |

---

## 4. Verbatim Disk-Grounded Key Theorems Along the Spine

1. **Statements & Final Assembly**
   - [Statements.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean#L3-L16): `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine` (imports only `Mathlib`).
   - [Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L4-L13): `riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh` and all 4 GRH/RH corollaries.
2. **Top-Level Endgame Spine** — [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L204)
   - `star_inequality` ([L121-L145](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L145)): `D.m * D.remainder ≤ D.logB ^ 2 * D.budget`.
   - `eventually_primeError_le_rpow` ([L149-L167](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L149-L167)): `∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)`.
   - `New.grh` ([L174-L190](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L174-L190)): passes to modulus `N₀ = 18480 * q` and applies `entireL_ne_zero_of_primeError_le`.
   - `New.zeros_on_line` ([L194-L196](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L194-L196)) & `New.zeta_zeros_on_line` ([L200-L204](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L200-L204)).
3. **Theorems A & B** — [New/Endgame/ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L48-L178)
   - `Data.heightPerRow_le` ([L48-L70](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L48-L70)), `Data.remainder_eq` ([L86-L112](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L86-L112)).
   - **Theorem A** `Data.short_forms` ([L138-L168](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L138-L168)).
   - **Theorem B** `Data.enough_forms` ([L173-L178](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L173-L178)).
4. **Theorem C** — [New/Endgame/LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L19-L92)
   - `Data.heightLe_volume_ratio_sq` ([L19-L32](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L19-L32)), `Data.heightLe_volume_rows` ([L39-L58](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L39-L58)).
   - **Theorem C** `Data.integral_forms_long` ([L63-L71](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L63-L71)).
   - `Data.exists_family_covolumeSq_le` ([L78-L92](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L78-L92)).
5. **Pillar 0 (Analytic Reduction)** — [New/Endgame/OneSidedCriterion.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L28-L99) & [New/Endgame/PrimeError.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L25-L111)
   - `entireL_ne_zero_of_primeError_le` ([L28-L36](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L28-L36)), `IsPolar.exists_window_sub_mul_le` ([L73-L99](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L73-L99)).
   - `primeError` ([L38-L39](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L38-L39)), `primeError_eq_sum` ([L60-L64](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L60-L64)), `isPolar_primeError` ([L69-L111](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L69-L111)).
6. **Admissible Data Existence** — [New/Data/DataExist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L20-L108)
   - `exists_three_term_free` ([L20-L36](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L20-L36)), `exists_mul_principal` ([L41-L45](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L41-L45)), `exists_data` ([L49-L108](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L49-L108)).

---

## 5. Modular Simplification & Translation Strategy (Bridging to Our Research)

Our existing local RH formalization in [RiemannHypothesisMathlib.lean](../../lean/RiemannHypothesisMathlib.lean#L88-L267) already proves direct Mathlib equivalences (`rh_01_mathlib_riemannHypothesis_iff_li_unit_disk`, `rh_02_mathlib_riemannHypothesis_iff_zero_orbit_variance`) and exact counterexamples/refutations (`rh_03`–`rh_06`) in Lean 4.

Rather than porting 113,621 lines monolithically, we can **translate and simplify in 4 clean, independently verifiable stages**, using Lean 4.15.0 (`lake env lean`) (Lean 4 backend) to freeze and machine-check each module as we go:

| Stage | Target Pillar | Source Footprint | Translation / Simplification Objective |
|---|---|---:|---|
| **Stage 1 (Recommended Start)** | **Pillar 0: Analytic Reduction** (`OneSidedCriterion` + `PrimeError` + `New.grh` -> `RiemannHypothesis`) | 18 files / 1,912 lines | Produce a clean, human-readable **Conditional RH/GRH Theorem**: *"Any one-sided bound $R_{N_0}(x) \le x^{\beta - 1}$ for non-split primes $\implies$ zero-free half-plane $\mathrm{Re}(s) > \beta$ $\implies$ `RiemannHypothesis` + Li unit-disk (`rh_01`) + zero-orbit variance (`rh_02`)."* Self-contained, zero Shimura/p-adic Hodge overhead! |
| **Stage 2** | **Endgame Squeeze** (`star_inequality` + `Data.short_forms` / `enough_forms` / `integral_forms_long` interface) | 5 files / 688 lines (`New/Main` + `New/Endgame`; 3 files / 474 lines beyond Stage 1) | Abstract Theorems A, B, and C behind a clean, minimal **Axiomatic Interface Structure** (`CovolumeSqueezeData`) so the entire algebraic squeeze ($h_{\mathrm{main}}$ cancellation, scale hierarchy $\log b \ll x \ll x_1 \ll b$, and window shifting) compiles in seconds and is readable in ~150 lines of prose + Lean. |
| **Stage 3** | **Pillar A & B Simplification** (Short forms, Seesaw, Enough forms / Filling) | ~173 `New/` files | Distill the Seesaw identity, level-prime excess cancellation (`heightPerRow_le`), and Petersson-type spanning (`enough_forms`) into clean mathematical exposition + Lean interface lemmas, identifying where `Lib/` dependencies can be swapped or simplified. |
| **Stage 4** | **Pillar C Simplification** (Integral forms are long: Determinant, Exchange, Selmer/Twists) | ~90 `New/` files | Distill the product-formula lower bound (`HeightLe.nonneg`), lift-volume ratio factorization, and `IsFitFamily` twist existence into modular components, targeting the sharpest simplification opportunities. |

> [!NOTE]
> **Build Resource Guardrail:** Full `lake build` of upstream `grh-compact/` requires Lean `v4.35.0`, 24 GB RAM, and 1–2+ hours on 12 cores. By translating Stage 1 and Stage 2 into our own clean Lean 4 workspace (checked by Lean 4.15.0 (`lake env lean`)), we get **fast, sub-minute local verification** while preserving 100% mathematical fidelity to the proven spine.
