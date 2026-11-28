# Stage 9 (Path B — Box #4 Core): Seesaw Unfolding, Cut Sums with Controlled Denominators

**Target:** `grh-compact/src/New/Seesaw/SeesawTheorem.lean` (`Data.exists_stage_cut` L39-75,
`Data.exists_isAdmissibleComb_unfolding` L81-126, feeding `Data.seesaw` L135-154).

**Module:** `C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/Stage9Box4SeesawUnfolding.lean`
(1 definition, 10 theorems, zero `sorry`, zero custom axioms; sole import
`Mathlib.Analysis.SpecialFunctions.Log.Basic`).

**Verification:** `ibw-compiler` query `STAGE9-SEESAW-FINAL-3`, `PROVE`, verdict `KERNEL_CHECKED`,
exit 0, source SHA-256 `51e323b69194d0ba97a32d03ebadb0ea6ad7828d0c6bebf8ee71231e34ed6ec4`,
output digest `736a67c415f359444bc3df02c21444e1eab2fbd75db45819d056a5fef036036b`.
Nine theorems depend on `[propext, Classical.choice, Quot.sound]`;
`stage9_orbit_card_dvd_pow` depends on `[propext]` only.
(Queries `STAGE9-SEESAW-FINAL` and `-FINAL-2` checked the pre-audit text, SHA `2007f9f6…`; the
audit's docstring and hypothesis fixes produced the final text checked by `-FINAL-3`.)

## 1. What Stage 9 kernel-checks

`IntegralAway n x` (for `x : ℚ`) means `x * n^j ∈ ℤ` for some `j` — a rational model of
upstream membership in `integralAway` (upstream: a subring of ℂ cut out by `l`-adic norms). For
`n = 0` it holds for every `x`, as upstream.

| Theorem | Upstream source (`SeesawTheorem.lean`) | Content |
|---|---|---|
| `stage9_integralAway_inv_of_dvd_pow` (S9-1) | L101 (`div_mem_integralAway`, case `d = 1`) | `c ∣ n^j → IntegralAway n (1/c)` |
| `stage9_integralAway_add` (S9-2) | closure used at L100 | sums stay integral away from `n` |
| `stage9_integralAway_mul` (S9-3) | closure used at L100-101 | products stay integral away from `n` |
| `stage9_integralAway_sum` (S9-4) | L100 (`.of_sum`) | finite sums stay integral away from `n` |
| `stage9_cut_sum_integralAway` (S9-5) | L98-101 | `∑_{t∈T} c(t)⁻¹ · S(t)` is integral away from `n` when each `c(t) ∣ n^j` |
| `stage9_cut_sum_abs_le` (S9-6) | in the spirit of L115, L122 (`sum_le_card_nsmul`, `Nat.cast_inv_le_one`) | `|cut sum| ≤ #T · B` |
| `stage9_cut_sum_stage_bound` (S9-7) | L115-122 | `#T ≤ C → |cut sum| ≤ C · B` |
| `stage9_size_le_cutBound_pow` (S9-8) | abstract recurrence behind L90-104 | `b 0 ≤ 1`, `b (k+1) ≤ C · b k` ⟹ `b k ≤ C^k` |
| `stage9_cut_sum_perm_invariant` (S9-9) | L124-125 (`sum_equiv (toPerm _)`, `coverMultiplicity_smul`) | the cut sum is invariant under a permutation stabilising `T` and the multiplicities |
| `stage9_orbit_card_dvd_pow` (S9-10) | direction of the header remark L16-17 | `orbit · stab = G`, `G ∣ n^j` ⟹ `orbit ∣ n^j` |

## 2. How the simplification maps to upstream

Upstream proves, by induction on the stage `k`, that the period of the `k`-fold indefinite chain
of lifts of a Poincaré series equals a constant times a linear functional of an *admissible
combination* `w`. One induction step replaces `S` by
`y ↦ ∑_{t ∈ T ϑ} (coverMultiplicity … t)⁻¹ • S (update y k t)`, and has four obligations:

1. **No new denominators away from the level norm** — modelled by S9-1 … S9-5.
2. **Size grows by one factor of `cutBound`** — modelled by S9-6, S9-7, with S9-8 the abstract
   recurrence giving `cutBound ^ k`.
3. **Invariance under the level action** — modelled by S9-9.
4. **The period identity** (the integral equals the cut sum, L105-114) — **not modelled**.

S9-10 is a one-line divisibility fact pointing in the direction of the reason cover
multiplicities divide a power of the level norm; it is not connected to the actual
`coverMultiplicity` (upstream an `ncard` of an image set) or to the pro-`q` groups involved.

## 3. Honest scope

This stage is the **arithmetic core** only, over `ℚ` with scalar values. Not re-proved, and still
upstream-only:

* the adelic groups, levels, gradings, Bessel subgroups, and the actual definition of
  `coverMultiplicity`; the existence of the cut `T` (`exists_cut_coverMultiplicity_dvd`,
  `hasNearLines_*`) and the fact that its multiplicities divide a power of the level norm —
  **hypothesis** `hc` of S9-5;
* stability of the cut under the level action and `coverMultiplicity_smul` — **hypotheses** `hT`,
  `hc` of S9-9;
* the bound `#T ≤ cutBound` (upstream L115-122, via `relIndex_principalLevel_le`, `card_Y_le`) —
  hypothesis `hT` of S9-7;
* the measure-theoretic unfolding and period identity (`exists_integral_eq_sum_over_cut`,
  `integral_besselGroup_unfold`, `integral_mul_formLift_swap`) and all theta-kernel content;
* values in a general ℂ-module `M` and the predicate `IsAdmissibleComb` itself: upstream
  combinations take values in a module and integrality is a property of the coefficients only;
  Stage 9 uses scalar `ℚ` values, so S9-5's hypothesis `hS` (the values are themselves integral
  away from `n`) is a feature of the model with no direct upstream counterpart;
* upstream bounds the sum of the weights, whereas S9-6 bounds `|∑ c⁻¹ S|`; the correspondence is
  in spirit, not literal;
* S9-8 is a generic recurrence; that the stage sizes satisfy it is S9-7 plus the unproved
  `#T ≤ cutBound`;
* S9-10 takes `orbit * stab = G` as a hypothesis rather than deriving it from a group action;
* the final `Data.seesaw` statement (non-zero constant `c`, existence of a good datum `Ψ`) and its
  other inputs `exists_isAdmissibleComb_reducedVacuum`, `exists_last_stage_map`,
  `exists_isGoodDatum_of_invariant`.

Stage 9 therefore does not by itself discharge Box #4; it kernel-checks the denominator, size and
invariance bookkeeping that the seesaw induction rests on.
