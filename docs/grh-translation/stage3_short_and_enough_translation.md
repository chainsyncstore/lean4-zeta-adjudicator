# Stage 3 Translation & Simplification: Pillars A & B (Short Forms & Enough Forms)

> [!IMPORTANT]
> **Scope:** Pillars A & B of `lsernau/grh-lean` (`grh-compact`): [New/Seesaw/SeesawTheorem.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean), [New/Columns/LocalStatement.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean), [New/Filling/FillingTheorem.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean), [New/Heights/OneDeterminant.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L88-L111), and [New/Endgame/ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L138-L178).
> **Our Clean Lean 4.15.0 + Mathlib Formalization:** [Stage3ShortAndEnough.lean](../../lean/Stage3ShortAndEnough.lean) (zero `sorry`, zero custom axioms, verified via Lean 4.15.0 (`lake env lean`)).

---

## 1. How Pillars A & B Discharge Stage 2's Upper-Bound Contracts

Pillars A & B supply the **upper bound** on the covolume $V$ and index $\delta$, plus the **spanning fraction** $n \ge (1 - 4/b^2)d$, needed by Stage 2's `CovolumeSqueezeData`:

```mermaid
flowchart TD
    subgraph PA["Pillar A: Short Forms (Seesaw + Columns)"]
        A1["Seesaw Identity (SeesawTheorem.lean:135)<br/>iota(P(c*phi)) = B^Psi(phi)"]
        A2["Archimedean Size Bound (LocalStatement.lean:201)<br/>normSq <= exp(B + h0 + 2*Sum(gain*log p) + B_err)"]
        A3["p-adic Divisibility (LocalStatement.lean:285)<br/>Submodule of index <= allowedLoss*dim has v >= gain - allowedLoss"]
        A4["Rational Rescaling q > 0 (S3-4 & S3-5)<br/>log q = Sum floor(allowedLoss - gain) log p<br/>=> 2*Sum(gain*log p) cancels!"]
        A1 --> A2 --> A4
        A1 --> A3 --> A4
    end

    subgraph PB["Pillar B: Enough Forms (Filling + Greedy Covering)"]
        B1["Filling Theorem (FillingTheorem.lean:22)<br/>IsSpread B (1/b^2) via Petersson moments"]
        B2["Potential Function psi(r) = 5 d log(1 + r/(d*eta))<br/>Spread gain Delta >= (r/(4d)) v (S3-1)<br/>Potential drop <= -v (S3-2)"]
        B3["Greedy Covering Induction (S3-3 & S3-3b)<br/>#t * dim(Col) <= 5 d log(1 + b^2)<br/>n >= (1 - 4/b^2) d"]
        B1 --> B2 --> B3
    end

    H["Unified Handoff (S3-6)<br/>Discharges thmA_covolume, thmAB_index, thmB_spanning<br/>in Stage 2 CovolumeSqueezeData"]
    A4 --> H
    B3 --> H
```

---

## 2. Core Simplified Engines Machine-Checked in Lean 4.15.0

| Theorem in `Stage3ShortAndEnough.lean` | Upstream Source (`grh-compact/src/`) | Mathematical Content |
|---|---|---|
| `stage3_spread_dimension_gain` (**S3-1**) | [OneDeterminant.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L88-L111) | Shows `IsSpread` on any subspace $F$ with $\dim F < (1 - 4\eta)d$ yields $\Delta \ge \frac{d - \dim F}{4d} v$ new dimensions |
| `stage3_potential_drop_le_neg_v` (**S3-2**) | [OneDeterminant.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L108-L110) | Proves $\psi(r') - \psi(r) \le -v$ via $\log(1 - u) \le -u$ whenever $r > 4\eta d$ and $r - r' \ge \frac{r}{4d} v$ |
| `stage3_greedy_covering_induction` & `stage3_enough_forms_from_spread` (**S3-3 / S3-3b**) | [OneDeterminant.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L97-L111) | Full strong-induction proof of `exists_few_translates` at $\eta = b^{-2}$: $k v \le 5 d \log(1 + b^2)$ and $(1 - 4/b^2) d \le d - r_{\mathrm{final}}$ |
| `stage3_short_forms_norm_cancellation` (**S3-4**) | [ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L143-L153) | Exact cancellation of $2\sum \mathrm{gain}(p)\log p$ by rational rescaling $\log q = \sum \lfloor \mathrm{allowedLoss}(p) - \mathrm{gain}(p)\rfloor \log p$ |
| `stage3_short_forms_index_budget` (**S3-5**) | [ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L154-L168) | Combines per-prime index loss with Pillar B's translate bound to prove $\delta \le 5 d \log(1 + b^2)\,\mathcal{B}$ |
| `stage3_discharge_thmA_and_thmB` (**S3-6**) | [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L78-L92) | Simultaneously produces $(n, V, \delta)$ satisfying `thmA_covolume`, `thmAB_index`, and `thmB_spanning` |

---

## 3. Honest Scoping of Heavy Automorphic Inputs

Our Stage 3 Lean 4.15.0 module proves the **entire quantitative covering, rescaling, and budget-cancellation engine** with zero `sorry`. What remains isolated upstream in `grh-compact/src/` (relying on `src/Lib/Weil`, `src/Lib/DiscreteSeries`, `src/Lib/Shimura`, `src/Lib/Adelic`) are the three automorphic/representation-theoretic input theorems that feed into this engine:
1. **`Data.seesaw`** ([SeesawTheorem.lean:135](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean#L135)): transfers the indefinite theta-lift chain of Poincaré series to the definite chain $B^\Psi$.
2. **`Data.weylNormSq_Bmu_le` & `Data.exists_indexDvd_Bmu_divisible`** ([LocalStatement.lean:201, 285](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L201-L307)): archimedean jet norms and $p$-adic Hecke-transfer divisibility.
3. **`Data.ramifiedColumns_fill_rows`** ([FillingTheorem.lean:22](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L22)): proves `IsSpread` via Petersson second-moment bounds.
