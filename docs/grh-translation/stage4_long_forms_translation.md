# Stage 4 Translation & Simplification: Pillar C (Integral Forms Are Long — Theorem C)

> [!IMPORTANT]
> **Scope:** Pillar C of `lsernau/grh-lean` (`grh-compact`): [New/Heights/Heights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean) (`77` lines), [New/Rows/LiftVolumeHeight.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean) (`127` lines), [New/Exchange/CrudeRows.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean) (`247` lines), [New/Selmer/FitTwistsExist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean) (`65` lines), and [New/Endgame/LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean) (`92` lines).
> **Our Clean Lean 4.15.0 + Mathlib Formalization:** [Stage4LongForms.lean](../../lean/Stage4LongForms.lean) (zero `sorry`, zero custom axioms, verified via Lean 4.15.0 (`lake env lean`)).

---

## 1. How Pillar C Discharges Stage 2's Lower-Bound Contract (`thmC_long`)

Pillar C proves **Theorem C** (`Data.integral_forms_long`): any almost-spanning family of $n \ge (1 - 4/b^2)d$ linearly independent rows with index $\le \delta$ and squared covolume $\le e^V$ must have covolume at least $d(h_{\mathrm{main}} - 3L)$:

$$d\bigl(h_{\mathrm{main}} - 3L\bigr) \;\le\; V + 2\delta \qquad (L = (\log b)\,\mathcal{B}).$$

The proof is an elegant **product-formula identity** on the constant family $1 = \bigl(\mathfrak{z}(\theta_\iota)/\mathfrak{z}(1)\bigr)^2 \cdot \bigl(\mathfrak{z}(1)^2/\mathfrak{z}(\theta_\iota)^2\bigr)$ across all $\ell$-adic embeddings $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$:

```mermaid
flowchart TD
    F["Fit Twists (FitTwistsExist.lean:24)<br/>theta_iota with bounded Selmer/congruence denominators"]
    L["Single-Lift Volume Heights (LiftVolumeHeight.lean:103)<br/>m lifts, each height <= d*k*(logB*B0 - dirCost)"]
    R["Volume Ratio Factorization (S4-6)<br/>HeightLe (2d(2L - h_main)) (z(1)^2 / z(theta)^2)"]
    CR["Crude-Row Basis Completion (S4-7)<br/>(d - n) <= (4/b^2) d rows, cost <= b^3/4<br/>=> HeightLe (V + 2*delta + d*b) (z(theta) / z(1))"]
    PF["Product Formula on 1 (S4-1..S4-5)<br/>(z(theta)/z(1))^2 * (z(1)^2/z(theta)^2) = 1<br/>=> 0 <= 2(V + 2*delta + d*b) + 2d(2L - h_main)"]
    TC["Theorem C Discharge (S4-8)<br/>d * (h_main - 3L) <= V + 2*delta<br/>(Discharges thmC_long in Stage 2)"]

    F --> L --> R --> PF
    F --> CR --> PF
    PF --> TC
```

---

## 2. Core Simplified Engines Machine-Checked in Lean 4.15.0

| Theorem in `Stage4LongForms.lean` | Upstream Source (`grh-compact/src/`) | Mathematical Content |
|---|---|---|
| `stage4_heightLe_mono` / `one` / `mul` / `prod` / `pow` (**S4-1..S4-4**) | [Heights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L36-L60) | Complete abstract `HeightLe` calculus (monotonicity, subadditivity, finite products, power scaling) |
| `stage4_heightLe_nonneg` (**S4-5**) | [Heights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L65-L77) | Product formula (over the abstract `HeightSystem` interface): any height bound $c$ for the constant family $1$ satisfies $0 \le c$ |
| `stage4_heightLe_volume_ratio_sq` (**S4-6**) | [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L19-L32) | Combines $m$ lift-volume ratio bounds (`m*k*B₀ = budget`, `m*k*dirCost = mainHeight`) + constant-ratio factor into `HeightLe (2d(2L - h_main)) (z1² / zθ²)` |
| `stage4_crude_rows_completion_bound` (**S4-7**) | [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L54-L55) | Proves `(d - n) * rowCost ≤ d * b` from `(1 - 4/b²) d ≤ n` and `rowCost ≤ b³/4` |
| `stage4_integral_forms_long` (**S4-8**) | [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L63-L71) | Full Theorem C proof via product formula on `(zθ/z1)² · (z1²/zθ²) = 1`, discharging `thmC_long` |

---

## 3. Complete 4-Stage Proof Spine Summary

With Stage 4 complete, **all 4 stages of our RH/GRH simplification & translation are kernel-checked in Lean 4.15.0 + Mathlib** with `0` `sorry` and `0` custom axioms:

| Stage | Module (`lean/`) | Theorems Kernel-Checked | Role in Proof Spine |
|---|---|---:|---|
| **Stage 1** | [Stage1AnalyticReduction.lean](../../lean/Stage1AnalyticReduction.lean) | 8 | Pillar 0: `primeError_eq_sum`, residue cancellation, `ε = 1/51`, `GRH → RH → rh_01 & rh_02` |
| **Stage 2** | [Stage2EndgameSqueeze.lean](../../lean/Stage2EndgameSqueeze.lean) | 7 | Endgame Squeeze: `heightPerRow_le`, `star_inequality`, window shift + `1/m` saving |
| **Stage 3** | [Stage3ShortAndEnough.lean](../../lean/Stage3ShortAndEnough.lean) | 7 | Pillars A & B: greedy covering (`exists_few_translates`), gain/loss rescaling, discharging `thmA_covolume`, `thmAB_index`, `thmB_spanning` |
| **Stage 4** | [Stage4LongForms.lean](../../lean/Stage4LongForms.lean) | 9 | Pillar C: `HeightLe` calculus & product formula, lift-volume factorization, crude-row completion, discharging `thmC_long` |
| **Total** | **4 Modular Lean 4.15.0 Libraries** | **31** | **End-to-end simplified spine (`[propext, Classical.choice, Quot.sound]`)** |

### Honest Scoping of Heavy Upstream Automorphic / Arithmetic Inputs
Just as in Stages 1 and 3, Stage 4 cleanly isolates the three deep arithmetic/automorphic existence theorems that remain upstream in `grh-compact/src/` (relying on `src/Lib/PadicHodge`, `src/Lib/GaloisRep`, `src/Lib/SiegelWeil`, `src/Lib/ClassField`):
1. **`exists_isFitFamily`** ([FitTwistsExist.lean:24](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean#L24)): constructs the twist family $\theta_\iota$ with bounded Selmer/congruence denominators.
2. **`heightLe_liftVolume_ratio`** ([LiftVolumeHeight.lean:103](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean#L103)): bounds each single lift's volume ratio via compressed Gram operators.
3. **`Data.crude_rows`** ([CrudeRows.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean)): constructs the basis-completing crude forms via grid-path seesaw exchanges.
