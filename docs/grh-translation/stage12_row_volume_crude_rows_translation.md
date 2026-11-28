# Stage 12 (Path B — Boxes #7 & #8, remaining): Row Volume Factorisation and Crude-Row Route Cost

**Targets:** `grh-compact/src/New/Rows/RowVolume.lean` — `normDet_sq_eq_pow_mul_det` (L15-19),
`Data.volume_iota_eq_prod_liftVolume` (L37-58); and
`grh-compact/src/New/Exchange/CrudeRows.lean` — `Data.HasRoute` (L44-47), `Data.hasRoute_succ`
(L52), `Data.gridPeriod_climb` (L109-114), `Data.exists_mul_endPeriod_mem_embValRing` (L120-…).

**Module:** `C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/Stage12RowVolumeCrudeRows.lean`
(7 theorems, zero `sorry`, zero custom axioms; imports
`Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`).

**Verification:** `ibw-compiler` query `STAGE12-ROWVOL-FINAL`, `PROVE`, verdict `KERNEL_CHECKED`,
exit 0, source SHA-256 `efff7c48fee40bdffb8e6edf4e3ee628c500f4f0505e2a5aa7e38ff10ce4378b`,
output digest `9772d2c5ff774cce63bd3175ec9b99e69ca4b52abdc81adbbec4c7b0f6b9285c`.
Six theorems depend on `[propext, Classical.choice, Quot.sound]`; `stage12_route_cost_le` on
`[propext]` only.

## 1. What Stage 12 kernel-checks

| Theorem | Upstream source | Content |
|---|---|---|
| `stage12_det_gram_eq_pow_mul_det` (S12-1) | `RowVolume.lean:15-19` | `uᴴ * u = a • S` ⟹ `det (uᴴ * u) = a^card n * det S` |
| `stage12_volume_factorisation` (S12-2) | shape of `RowVolume.lean:52-58` | `Z = c^D ∏ dS j`, `lam j = (a j)^D · dS j`, `a j ≠ 0` ⟹ `Z = (c / ∏ a j)^D ∏ lam j` |
| `stage12_volume_ne_zero` (S12-3) | consistency with `RowVolume.lean:37-38` | `c ≠ 0`, all `dS j ≠ 0` ⟹ `c^D ∏ dS j ≠ 0` |
| `stage12_route_cost_sum` (S12-4) | `CrudeRows.lean:52, 109` | `∑_{i<j} (4i + 2) = 2·j·j` |
| `stage12_route_cost_le` (S12-5) | `CrudeRows.lean:109-114` | `cost 0 = 0`, `cost (j+1) ≤ cost j + (4j+2)` ⟹ `cost j ≤ 2·j·j` |
| `stage12_period_div_comp` (S12-6) | `CrudeRows.lean:113-114` (`div_div`) | `x = β·(T / d / c)` ⟹ `x = β·(T / (d·c))` |
| `stage12_prod_le_exp_sum` (S12-7) | `CrudeRows.lean:126, 134-135` | positive `f i` with `log (f i) ≤ c i` ⟹ `∏ f i ≤ exp (∑ c i)` |

## 2. How the simplification maps to upstream

**Row volume.** Upstream `normDet_sq_eq_pow_mul_det` says: if `⟨u x, u y⟩ = a ⟨x, S y⟩` for all
`x, y` then `normDet(u)² = a^(dim U) · det S`. In matrix form the hypothesis is `uᴴ u = a • S`
and `normDet(u)² = det (uᴴ u)`; S12-1 is then `det_smul`. `volume_iota_eq_prod_liftVolume` applies
that lemma to the total lift `Θ` and to each single lift, uses that each Hecke operator has the
same determinant on the good forms of `W_j` and of `Y_0` (`det_heckeOnGood_eq`) and that these
spaces have equal dimension, and rearranges to
`𝔷 = ‖c‖^D ∏ λ_j`; S12-2 is the rearrangement over an arbitrary field.

**Crude rows.** `Data.gridPeriod_climb` proves, by induction on `j`, a route of cost `2·j·j` from
path `0` to path `j`, composing the route so far with the one-step route of cost `4j + 2`
(`hasRoute_succ`) via `CostsSquares.mul` (upstream order `g'.mul g`), which needs
`(4j+2) + 2·j·j ≤ 2·(j+1)·(j+1)`; S12-4 and S12-5 are that cost arithmetic, and S12-6 is the
accompanying composition of the period divisors (`(T/d)/c = T/(d·c)` by `div_div`, matching upstream L112-114 verbatim). S12-7 is the step bounding the clearing integer `N`, a product, by
an exponential via the sum of logarithms.

## 3. Honest scope

This stage is **determinant, product and cost bookkeeping only**. Not re-proved, and still
upstream-only:

* `normDet` and the identification `normDet(u)² = det(u* u)` on inner product spaces
  (`normDet_sq`), and the translation of the inner-product hypothesis into `uᴴ u = a • S` — the
  latter is the **hypothesis** `h` of S12-1, so S12-1 is one application of `det_smul`;
* everything that produces the inputs of S12-2: injectivity of the lifts and the inner-product
  formulas (`auxLift_injective_and_hasSum_inner`, `hasSum_inner_triLift`,
  `exists_common_hecke_rallis`, `inner_weightedChain_eq`), and the determinant of the Hecke operator
  on good forms (`det_heckeOnGood_eq`, which transfers the Hecke determinant between the good
  forms on `W_j` and on `Y_0`), and the equality of dimensions
  `rowDim = finrank (goodForms (spaceW j))` (`finrank_rows_eq_finrank_goodForms`), which is why
  one exponent `D` serves all lifts — the factorisation `Z = c^D ∏ dS j` is the **hypothesis**
  `hZ`;
* upstream's statement is about norms `‖c ϑ‖` of complex numbers and real volumes; S12-2 is the
  same rearrangement over an arbitrary field without norms, so it is the shape of the algebra, not
  the literal upstream identity;
* the `CostsSquares (m·m) c` clause of `volume_iota_eq_prod_liftVolume` (a `HeightLe` bound on
  `‖c(θ ι)/c(1)‖⁻²` for fit families) is not modelled at all;
* S12-3 is not how upstream proves `𝔷 ≠ 0` (it uses injectivity of the lift, L50-51);
* `Data.HasRoute`, `IsTidy`, grid data and grid periods, `hasRoute_succ` itself (L52-104), and
  `CostsSquares.mul`: S12-4/S12-5 only do the arithmetic of the cost parameter, with the step bound
  as a **hypothesis** `hstep`;
* S12-6 is `div_div` plus commutativity; that the periods are multiples at all is upstream;
* the integrality statement of `exists_mul_endPeriod_mem_embValRing` and the actual bound
  `log N ≤ x⁹⁹·b²` (via `boxes_endWeightData_le`, `le_of_hasLogBound`) — S12-7 takes the
  termwise logarithm bounds as **hypothesis** `h`; upstream's `N` is a product of natural numbers
  times one further factor `(ν^m)²` (split by `log_mul`), and upstream bounds the total logarithm
  by `x⁹⁹·b²` rather than term by term;
* `Data.exists_isTidy_integral_eq_gridPeriod` (L23-40), `Data.endPeriod_le` (L156-184) and
  `Data.crude_rows` (L191-247) themselves — none of these is modelled.

Stage 12 therefore does not by itself discharge the remaining parts of Boxes #7/#8; it
kernel-checks the determinant identity, the volume rearrangement and the route-cost induction they
rest on.
