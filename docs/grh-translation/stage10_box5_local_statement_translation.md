# Stage 10 (Path B — Box #5 Core): Local Statement, Size Bound and Divisibility Arithmetic

**Target:** `grh-compact/src/New/Columns/LocalStatement.lean` — `Data.weylNormSq_Bmu_le`
(L201-226), `Data.IsMarked.hasType_prod_markOperator_pow` (L233-240),
`Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked` (L255-260),
`Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul` (L272-276),
`Data.exists_indexDvd_Bmu_divisible` (L285-307).

**Module:** `C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/Stage10Box5LocalStatement.lean`
(10 theorems, zero `sorry`, zero custom axioms; imports
`Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`).

**Verification:** `ibw-compiler` query `STAGE10-LOCAL-FINAL-2`, `PROVE`, verdict `KERNEL_CHECKED`,
exit 0, source SHA-256 `eb43e731935836846338d880d746ceeafad21d8810f29787062f377801cc98ec`,
output digest `0947fe17bad1634aad857ee4d9bfd5acfce33ae9b5bf4039a993b1c5f6fea7eb`.
All 10 theorems depend only on `[propext, Classical.choice, Quot.sound]`.

**Audit history:** the first text (query `STAGE10-LOCAL-FINAL`, SHA `b8e7b867…`) received
`HOLD_FIX_REQUIRED`: its threshold theorems were stated over integers with a hypothesis
`2·L ≤ A`, which does not match upstream, where `gain`, `loss`, `allowedLoss` are real,
`allowedLoss = 3·loss` for a non-split prime, and the step rests on `1 ≤ loss` (L297-298). The
current text restates S10-3/S10-4 over the reals with hypothesis `1 ≤ L` and adds S10-3b/S10-4b.

## 1. What Stage 10 kernel-checks

The upstream "gauge" `weylGauge` of a form at a prime `p` is modelled by a real number `g`; the
statement `GaugeLe 1 (p ^ c) x` by `g ≤ p ^ c` (real power); scaling a form by `p ^ (-β)` multiplies
its gauge by `p ^ β` because `‖p‖ = p⁻¹` (`weylGauge_smul`, `norm_p_eq_inv`).

| Theorem | Upstream source (`LocalStatement.lean`) | Content |
|---|---|---|
| `stage10_integral_of_gaugeLe` (S10-1) | L289-291 (the local `have k`) | `g ≤ p^c`, `c ≤ -β` ⟹ `p^β · g ≤ 1` |
| `stage10_gaugeLe_pow_jet_smul` (S10-2) | L272-276 | `g ≤ p^(m·c + L − G)`, `m·c ≤ j` ⟹ `p^(−j) · g ≤ p^(L − G)` |
| `stage10_threshold` (S10-3) | L285-286, L292, L297-298 | reals `G`, `L`, integer `β`: `β < G − 3L + 1`, `1 ≤ L` ⟹ `2L − G ≤ −β` |
| `stage10_threshold_jet` (S10-3b) | L303 | same hypotheses ⟹ `L − G ≤ −β` |
| `stage10_marked_divisible` (S10-4) | L255-260 with L299-303 | `g ≤ p^(2L − G)` ⟹ `p^β · g ≤ 1` |
| `stage10_jet_divisible` (S10-4b) | L272-276 with L303 | `g ≤ p^(m·c + L − G)`, `m·c ≤ j` ⟹ `p^β · (p^(−j) · g) ≤ 1` |
| `stage10_integral_add` (S10-5) | L301-303 (`add_mem`) | `s ≤ max a b`, `a ≤ 1`, `b ≤ 1` ⟹ `s ≤ 1` |
| `stage10_index_prod_dvd` (S10-6) | L233-240 (`HasType.prod`) | indices dividing `p^(c i)`, `c i ≤ C` ⟹ product divides `p^e`, `e ≤ #s · C` |
| `stage10_size_chain` (S10-7) | shape of the bound at L201-226 | `N 0 ≤ exp B`, `N (j+1) ≤ exp (s j) · N j` ⟹ `N m ≤ exp (B + ∑_{j<m} s j)` |
| `stage10_exp_gain_sum` (S10-8) | an identity about the gain term at L203 | `exp (2 ∑_p gain(p) log p) = ∏_p p^(2·gain(p))` for natural `gain` |

## 2. How the simplification maps to upstream

`Data.exists_indexDvd_Bmu_divisible` produces, for each prime `p` and each integer `β` below
`gain(p) − allowedLoss(p) + 1`, a sublattice `S` of the `p`-integral columns of index dividing
`p^l` on which `p^(−β) • B_μ φ` is integral. Its proof is a case split; in each case a `GaugeLe`
bound with some exponent `c` is converted to integrality by the local step `k` (S10-1) once
`c ≤ −β`. For a non-split prime, `allowedLoss = 3·loss` and upstream derives `1 ≤ loss`
(L297-298), so `β < gain − 3·loss + 1 ≤ gain − 2·loss`; this is S10-3 (and S10-3b for the weaker
exponent `loss − gain`). In the marked case `S = Y^m M + p^j M`; the two pieces are S10-4
(exponent `2·loss − gain`) and S10-4b (the jet piece, S10-2 followed by S10-1), combined by
`add_mem`, whose numeric content for an ultrametric gauge is S10-5. The index of `S` is bounded
through `HasType.prod`, whose exponent additivity is S10-6. S10-7 and S10-8 are exponential
bookkeeping related to the archimedean size bound `weylNormSq_Bmu_le`.

## 3. Honest scope

This stage is **valuation and exponent arithmetic only**. Every `GaugeLe` input bound is a
**hypothesis** (`hg`) here. Not re-proved, and still upstream-only:

* the definitions of `weylGauge`, `GaugeLe`, `integralFormsAt`, `IndexDvd`, `HasType`, and the fact
  that the gauge is ultrametric and scales by `‖p‖ = p⁻¹` — the model simply uses a real `g`;
* linearity of `B_μ` in the column (`map_smul`, L274), used upstream to move the scalar `p^j` out,
  is not modelled;
* the Hecke transfer (`exists_hecke_transfer`, L50), `mem_raises` (L106), the mark operators
  (`exists_move_markOperator` L148, `gaugeLe_markOperator_pow` L184), and all four `GaugeLe`
  lemmas L246-276 — Stage 10 proves only the final exponent comparisons, not the gauge bounds;
* `1 ≤ loss(p)` (upstream L297-298) is a **hypothesis** (`hL`) of S10-3/S10-3b/S10-4/S10-4b, and
  `allowedLoss = 3·loss` (the non-split case of the upstream definition) is built into the
  statements rather than derived;
* S10-2's and S10-4b's `hj` (`m·c ≤ j`) is a **hypothesis**; upstream obtains it from
  `collisionSum_le` and `Nat.le_ceil` (L274-275);
* the other cases of `exists_indexDvd_Bmu_divisible` are not modelled: `p = N` (via
  `exists_indexDvd_fourierOp_pow`), the unmarked non-split case (via `mul_collisionSum_le_loss`,
  needing `m·c + L − G ≤ −β`), and the gain-free case (via `gaugeLe_one`, L306-307, where upstream
  uses integer discreteness: `norm_cast`, `lia`);
* S10-5 assumes the ultrametric inequality `s ≤ max a b` as a hypothesis;
* S10-6 models `IndexDvd`/`HasType.prod` by plain divisibility of natural numbers (upstream
  `IndexDvd` is a determinant-divisibility notion with real exponents); upstream's final exponent
  bound `≤ 3·loss(p)·dim(columns)` (stated L234, derived L238-240) is **not** derived, only
  `≤ #s · C`;
* S10-7 is a generic telescoping recurrence: upstream's proof (L204-226) is not literally a step
  recurrence, and the identification of `B + ∑ s j` with
  `B + h₀ + 2∑ gain·log p + budget` (L207-226) is not proved;
* S10-8 is an identity about `exp`/`log` with a natural-number `gain`; upstream `gain` is real and
  the term at L203 is never rewritten as a product there.

Stage 10 therefore does not by itself discharge Box #5; it kernel-checks the exponent arithmetic
that turns the upstream gauge bounds into the divisibility and size statements.
