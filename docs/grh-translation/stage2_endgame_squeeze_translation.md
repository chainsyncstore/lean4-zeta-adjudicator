# Stage 2 Translation & Simplification: Endgame Covolume Squeeze

> [!IMPORTANT]
> **Scope:** The top-level endgame squeeze of `lsernau/grh-lean` (`grh-compact`), covering [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean) (`204` lines), [New/Endgame/ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean) (`178` lines), and [New/Endgame/LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean) (`92` lines).
> **Our Clean Lean 4.15.0 + Mathlib Formalization:** [Stage2EndgameSqueeze.lean](../../lean/Stage2EndgameSqueeze.lean) (zero `sorry`, zero custom axioms, verified via Lean 4.15.0 (`lake env lean`)).

---

## 1. The Algebraic Engine in One Equation

Every analytic and automorphic ingredient in `grh-compact` converges onto a single two-sided bound on the log-covolume $V + 2\delta$ of an $n$-element family of linearly independent cusp forms ("rows") inside a target space of dimension $d = \mathrm{rowDim}$:

$$d\bigl(h_{\mathrm{main}} - 3L\bigr) \;\underbrace{\le}_{\text{Theorem C}}\; V + 2\delta \;\underbrace{\le}_{\text{Theorems A \& B}}\; d\Bigl(h_{\mathrm{main}} - m\cdot\mathrm{rem} + L + 4x^{99} + 10\log(1+b^2)\,\mathcal{B}\Bigr)$$

where $L = (\log b)\,\mathcal{B}$ and $\mathcal{B} = f a \log^3 b$. Dividing by $d > 0$ cancels $h_{\mathrm{main}} = m k \mathsf{U}$ identically, leaving:

$$m \cdot \mathrm{rem} \;\le\; 4L + 4x^{99} + 10\log(1 + b^2)\,\mathcal{B} \;\le\; (\log b)^2\,\mathcal{B}. \qquad (\star)$$

Finally, substituting `Data.remainder_eq` and shifting the secondary scale $x_1$ into the Pillar 0 window $[t, t^2]$ divides through by $m \approx \sqrt{x}$ to deliver the **square-root saving** $R_{N_0}(x) \le x^{8\varepsilon - 1/2}$ that triggers Stage 1 (`OneSidedCriterion` $\to$ `GRH` $\to$ `RH`).

---

## 2. Exact Cancellations & Theorem Mapping

```mermaid
flowchart TD
    A["Theorem A: Short Forms<br/>V <= n(h_main - m*rem + L)<br/>index <= #t * dim(Col) * B"]
    B["Theorem B: Enough Forms<br/>(1 - 4/b^2) d <= n<br/>#t * dim(Col) <= 5 d log(1+b^2)"]
    C["Theorem C: Integral Forms Long<br/>d(h_main - 3L) <= V + 2 delta<br/>(S2-2: Product Formula)"]
    H["Level-Prime Excess Cancellation<br/>m*a*(w + G) cancels identically<br/>(S2-1: stage2_heightPerRow_le)"]
    S["Main Inequality (*)<br/>h_main cancels; b^2 cancels<br/>m * rem <= (log b)^2 * B<br/>(S2-4 & S2-5)"]
    W["Window Shift & 1/m Saving<br/>R_{N0}(x) <= (log b)^2 B / (m a #thick) + W_err<br/>(S2-6 & S2-7)"]
    S1["Stage 1: Pillar 0 Analytic Reduction<br/>GRH -> RH -> Li Unit-Disk & Orbit Variance"]

    H --> A
    A --> S
    B --> S
    C --> S
    S --> W
    W --> S1
```

| Theorem in `Stage2EndgameSqueeze.lean` | Upstream Source (`grh-compact/src/`) | Key Cancellation / Mathematical Content |
|---|---|---|
| `stage2_heightPerRow_le` (**S2-1**) | [ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L48-L70) | Level prime $N$ cancels `m * a * (w + G)` identically against the $m$ theta-lift excesses |
| `stage2_integral_forms_long_core` (**S2-2**) | [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L63-L71) | Product formula `HeightLe.nonneg` on $(\mathfrak{z}(\theta)/\mathfrak{z}(1))^2(\mathfrak{z}(1)^2/\mathfrak{z}(\theta)^2) = 1$ yields Theorem C |
| `stage2_crude_neg_h_bound` (**S2-3**) | [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L128-L131) | Bounds `-h ≤ b² x⁹⁹` for the `(d - n)` missing dimensions |
| `stage2_covolume_squeeze_before_div` (**S2-4**) | [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L132-L141) | Cancels `b²` in `(4/b²) d · (b² x⁹⁹) = 4 d x⁹⁹` |
| `stage2_star_inequality` (**S2-5**) | [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L145) | Divides by `d > 0`, cancels `h_main`, proves `m * rem ≤ (log b)² * 𝓑` |
| `stage2_primeError_bound_of_star_and_window` (**S2-6**) | [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L149-L167) | Isolates $R_{N_0}(x)$ via `Data.remainder_eq` + Pillar 0 window shift, exposing the `1/m` saving |
| `stage2_endgame_full_chain` (**S2-7**) | [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L167) | End-to-end assembly from `CovolumeSqueezeData` (Theorems A, B, C) directly to `R_x ≤ target` |

---

## 3. Clean Handoff to Stages 3 & 4

`CovolumeSqueezeData` defines the **exact mathematical contract** that Stages 3 and 4 must discharge:
- **Stage 3 (Pillars A & B):** Construct the short-form family & spanning set discharging `thmA_covolume`, `thmAB_index`, and `thmB_spanning` (`New/Seesaw`, `New/Columns`, `New/Filling`, `New/RealPlace`).
- **Stage 4 (Pillar C):** Construct the fit twist family & lift-volume factorization discharging `thmC_long` (`New/Selmer`, `New/Rows`, `New/Exchange`, `New/Heights`).
