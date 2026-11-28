# Stage 13 (Path B — Box #9 Core): Fit Twists, Prime-Budget Summation

**Target:** `grh-compact/src/New/Selmer/FitTwistsExist.lean` — `exists_isFitFamily` (L24-…),
in particular the summed budgets (L38-54) and the local lemma `L` (L41-43).

**Module:** `C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/Stage13Box9FitTwists.lean`
(7 theorems, zero `sorry`, zero custom axioms; sole import
`Mathlib.Analysis.SpecialFunctions.Log.Basic`).

**Verification:** `ibw-compiler` query `STAGE13-FIT-FINAL`, `PROVE`, verdict `KERNEL_CHECKED`,
exit 0, source SHA-256 `b07aefe1cd39716639629b3e04dbcacde0f83d0e26f99a7b286b2d84e4b1ef50`,
output digest `dfb66f9a294e9624cd34572c15c499061bb67898bd2242be1011cc4baae857bd`.
All 7 theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## 1. What Stage 13 kernel-checks

| Theorem | Upstream source (`FitTwistsExist.lean`) | Content |
|---|---|---|
| `stage13_coprime_prod` (S13-0) | auxiliary | `x` coprime to each `f i` ⟹ coprime to `∏ f i` |
| `stage13_prod_prime_pow_dvd` (S13-1) | behind `L`, L41-43 | primes `l ∈ T`, `l^(e l) ∣ a` ⟹ `∏_{l∈T} l^(e l) ∣ a` |
| `stage13_sum_val_log_le` (S13-2) | `L`, L41-43 (case `a > 0`) | `∑_{l∈T} e l · log l ≤ log a` |
| `stage13_sum_budget_le` (S13-3) | in the spirit of L46-48 | `∑_{l∈T} (∑_i e i l) · log l ≤ ∑_i log (a i)` |
| `stage13_budget_halves` (S13-4) | L53 (`add_halves`) | two parts each summing to `≤ B/2` ⟹ total `≤ B` |
| `stage13_lt_floor_succ` (S13-5) | L37 | `x < ⌊x⌋₊ + 1` |
| `stage13_scaled_budget` (S13-6) | auxiliary (the product `r * rowBudget` appears at L37) | `∑ β l · w l ≤ B`, `r ≥ 0` ⟹ `∑ r·(β l · w l) ≤ r·B` |

## 2. How the simplification maps to upstream

`exists_isFitFamily` chooses, for every prime `ℓ` and embedding, a twist whose Selmer length is
cut off at `⌊r · rowBudget ℓ⌋₊ + 1`, and must show that the local budgets, summed over any finite
set `T` of primes, fit: `∑_{l∈T} rowBudget l · log l ≤ B₀` and
`∑_{l∈T} 9·crudeUnit l · log l ≤ x^999` (L38-39). The budgets are real-weighted combinations of
`ℓ`-adic valuations of four fixed integers (`chosenGroupOrder`, the Tate–Shafarevich integer `X` of
`exists_length_shaOdd_le`, `gProd = g₀g₁`, and the factorial product inside `lambdaLoss`) plus a
term `(1/2)^ℓ`; the class number and discriminant enter only afterwards, in bounding `log X`; the
local lemma `L` (L41-43) says `∑_{l∈T} v_l(a) · log l ≤ log⁺ a`, which is S13-2 (S13-1 is its
arithmetic content: distinct prime powers dividing `a` have product dividing `a`). S13-3 is the
same statement for several integers at once. The final step (L53) splits `B₀` into two halves, each
bounded by `le_of_hasLogBound`; S13-4 is that split. S13-5 is the defining property of the
cut-off length.

## 3. Honest scope

This stage is **summation arithmetic only**. Not re-proved, and still upstream-only:

* all Selmer-theoretic content: `exists_row_for_all_twists`, `exists_hasRow_auxPair`,
  `exists_mFoldTwist_selmerLengthLe`, `denominatorLe_rowBudget`, `IsFitFamily`, `DenominatorLe`,
  and the construction of the twists themselves (L25-37, L55-…);
* the definitions of `rowBudget`, `crudeUnit`, `loss`, `lambdaLoss` and the fact that they are
  bounded by sums of valuations of specific integers (the `push_cast`/`grw` chain L44-49) — S13-2
  and S13-3 take the divisibility `l^(e l) ∣ a` as a **hypothesis** `h` and are not instantiated at
  the upstream integers. Upstream the valuations carry real coefficients (`h₂^27`,
  `4·f·10^6·m/k`, `b₁`); S13-3 treats unit coefficients only, and the weighted combination is not
  modelled;
* upstream `rowBudget`, `crudeUnit`, `loss` are `NNReal`-valued, `D.r` is a natural number, and the
  floor in `⌊D.r * rowBudget D ℓ⌋₊` is taken in `NNReal`; Stage 13 works in `ℝ` throughout, and no
  cast lemma connecting the two is proved;
* upstream `L` uses `padicValNat` and `log⁺`, covering `a = 0`; S13-2 assumes `a > 0` and uses an
  arbitrary exponent function with `l^(e l) ∣ a` (which `padicValNat` satisfies, but that
  instantiation is not carried out here);
* the non-valuation parts of the budget: the geometric-series term
  (`hasSum_coe_mul_geometric_of_norm_lt_one`, L46-47), `log_le_self`, the class-number and
  Tate–Shafarevich bounds (`classNumber_le`, `exists_length_shaOdd_le`), the discriminant identity
  (`abs_discr_eq_rootDiscr_pow`) — none is modelled;
* the two halves themselves: S13-4 takes `≤ B/2` for each part as **hypotheses** `h1`, `h2`;
  upstream obtains them from `le_of_hasLogBound` (L53), and the second budget `≤ x^999` (stated L39,
  discharged L54) is not modelled;
* S13-5 is a standard property of the floor; that this length suffices for `denominatorLe_rowBudget`
  is upstream;
* S13-0 and S13-6 are auxiliary and correspond to no single upstream line; in particular upstream
  never sums `r`-scaled budgets — `r` occurs only inside the cut-off at L37.

Stage 13 therefore does not by itself discharge Box #9; it kernel-checks the valuation-sum
inequality and budget bookkeeping on which the prime-budget summation rests.
