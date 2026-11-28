# Stage 11 (Path B — Box #6 Core): Filling Theorem, Averaging and Spread Arithmetic

**Targets:** `grh-compact/src/New/Filling/FillingTheorem.lean` — `Data.ramifiedColumns_fill_rows`
(L22-40), `Data.finrank_rows_ne_zero` (L45-47); and the averaging step of
`grh-compact/src/New/Filling/Moments.lean` — `Fits.exists_translate_finrank_comap_le` (L301-345).

**Module:** `C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/Stage11Box6FillingSpread.lean`
(7 theorems, zero `sorry`, zero custom axioms; sole import
`Mathlib.Analysis.SpecialFunctions.Log.Basic`).

**Verification:** `ibw-compiler` query `STAGE11-FILLING-FINAL`, `PROVE`, verdict `KERNEL_CHECKED`,
exit 0, source SHA-256 `8ac392a8a95fba16ad57b5452495a77121280344c06c9bb340377b1e4386f816`,
output digest `9f330d8c4a25997418dcd413d7272a3d7191defe07a4071c8d8be6cf9d993889`.
All 7 theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## 1. What Stage 11 kernel-checks

Upstream `IsSpread B η` (`OneDeterminant.lean:90-92`) says: for every subspace `F` of share
`φ = dim F / dim W`, some index `s` has `dim (B s)⁻¹F ≤ ((1 + φ)/2 + η) · dim V`. Stage 11 works
with real numbers standing for these dimensions.

| Theorem | Upstream source | Content |
|---|---|---|
| `stage11_exists_translate_le` (S11-1) | `Moments.lean:319-323` (`exists_le_of_sum_le`) | `d s − ε − r s ≤ m s` for all `s`, averages of `r`, `m` at most `R`, `M` ⟹ `∃ s, d s ≤ ε + R + M` |
| `stage11_spread_form` (S11-2) | `Moments.lean:307` vs `319-320` | `D/2·(1 + 9η₀ + φ) ≤ ((1+φ)/2 + 19/2·η₀)·D` |
| `stage11_absorb_errors` (S11-3) | `FillingTheorem.lean:35-38`, `ChainValuation.lean:236-238` | `x ≤ ((1+φ)/2 + η₁)D`, `y ≤ x + η₂D`, `η₁+η₂ ≤ η` ⟹ `y ≤ ((1+φ)/2 + η)D` |
| `stage11_error_le_half` (S11-4) | numeric instance for `FillingTheorem.lean:38` | `19 ≤ b²` ⟹ `19/2·b⁻⁴ ≤ ½·b⁻²` |
| `stage11_total_error_le` (S11-4b) | `FillingTheorem.lean:23, 38` | with `k·(N−1)⁻¹ ≤ ½·b⁻²`: `19/2·b⁻⁴ + k·(N−1)⁻¹ ≤ b⁻²` |
| `stage11_kept_dimension` (S11-5) | header, `FillingTheorem.lean:5` | `d ≤ ((1+φ)/2 + η)D` ⟹ `((1−φ)/2 − η)D ≤ D − d` |
| `stage11_rows_ne_zero` (S11-6) | `FillingTheorem.lean:45-47` | `0 < D`, `η < ½` ⟹ `¬ (D ≤ ((1+0)/2 + η)·D)` |

## 2. How the simplification maps to upstream

`Fits.exists_translate_finrank_comap_le` sums, over the finite level group, the variance inequality
`finrank U_s − ε − ∑‖R P e_x‖² ≤ Re⟨dyadSum, dyadSum⟩` (`finrank_sub_le_re_inner_dyadSum`), bounds
the summed right-hand side by the second moment of the amplitude sums, and extracts one good
translate with `exists_le_of_sum_le`; S11-1 is that extraction with the summed bounds as
hypotheses. S11-2 compares the averaged threshold with the `IsSpread` threshold of the statement.
`Data.ramifiedColumns_fill_rows` then inserts the ramifying operator, which costs
`#s·(N−1)⁻¹·dim Column` (`ramifyingOp_finrank_comap_and_short`), and absorbs both errors into
`b⁻²`; S11-3 is the absorption and S11-4/S11-4b a numeric instance of the final inequality.
`Data.finrank_rows_ne_zero` applies the spread bound to `F = ⊤`: if the rows were zero, the share
is `0/0 = 0` in Lean and the preimage is everything, giving `dim Col ≤ (½ + b⁻²)·dim Col`, which is
impossible; S11-6 is that contradiction.

## 3. Honest scope

This stage is **averaging and dimension arithmetic only**, over real numbers. Not re-proved, and
still upstream-only:

* the variance inequality itself (`finrank_sub_le_re_inner_dyadSum`, `OneDeterminant.lean:67-82`)
  — **hypothesis** `hvar` of S11-1;
* the second-moment bound (Petersson formula for Poincaré series, amplitude sums, positive-type
  argument `sum_le_of_positive_type`, `Moments.lean:328-337`) — **hypothesis** `hm` of S11-1; the
  bound `∑‖(P*P − 1)e_x‖ ≤ ε` (`sum_norm_amplitudeSum_le 0`, `Moments.lean:322`) is not modelled
  (`ε` is a free parameter); and the remainder bound `∑‖R P e_x‖²` (trace terms of the idempotents
  `1 − g_i`, `hb'` at `Moments.lean:317-318`, used in `338-345`) — **hypothesis** `hr` of S11-1;
* S11-1 is stated with a free average bound `ε + R + M`; that upstream's bounds combine to
  `columnDim/2·(1 + 9b⁻⁴ + φ)` is not derived. Upstream does not average the remainder: it
  extracts `s` from `∑ (d s − ε − r) ≤ |G|·columnDim/2·(1+9b⁻⁴+φ)` and absorbs `ε` and `r`
  afterwards (L338-345); S11-1's averaged `r` is a generalisation of that;
* S11-2 only compares the two thresholds; upstream's last step (`Moments.lean:338-345`) also has
  to absorb trace terms of the idempotents `1 − g_i` using hypothesis `hb`, which is not modelled
  (the slack `5·η₀·D` shown by S11-2 is where those terms go, but this is not proved);
* the ramifying-operator bound `dim comap ≤ dim p + #s·(N−1)⁻¹·dim Column`
  (`ChainValuation.lean:236-238`) — **hypothesis** `hy` of S11-3;
* S11-4/S11-4b are numeric instances: upstream closes the corresponding inequality
  (`FillingTheorem.lean:38`) with `le_of_hasLogBound` on the data's own constants, with
  `b⁹ ≤ N − 1` (L24); here `19 ≤ b²` and `k·(N−1)⁻¹ ≤ ½·b⁻²` are **hypotheses**, and the relation
  between the filling's `S.b` and the data's `D.b` is not modelled;
* S11-5 is a restatement of the spread bound as a lower bound on what is kept modulo `F`; it does
  not use rank–nullity for an actual linear map;
* S11-6 takes the instance of the spread bound at `F = ⊤` with share `0` as given (it is the
  negated conclusion's premise); that zero rows give share `0` and full preimage is upstream's
  `finrank_top` step, and `η < ½`, `0 < D` are hypotheses;
* all representation-theoretic content: central idempotents, `piTensorElem`, the level group,
  the Poincaré map, the definition of rows and columns, and the `finrank_mono` / `asAlgebraHom`
  identification steps of `FillingTheorem.lean:32-36, 39-40`.

Stage 11 therefore does not by itself discharge Box #6; it kernel-checks the averaging and the
threshold arithmetic around the upstream second-moment bound.
