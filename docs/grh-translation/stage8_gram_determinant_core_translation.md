# Stage 8 (Path B — Boxes #7 & #8 Core): Gram-Determinant & Height-Assembly Core

**Targets:** `grh-compact/src/New/Heights/OneDeterminant.lean` L124-149 (`one_determinant`) and
`grh-compact/src/New/Rows/LiftVolumeHeight.lean` L24-38 (`compressedGramOp`,
`adjoint_comp_eq_conj_smul`, `det_compressedGramOp`).

**Module:** `C:/DevWorkspace/FBP/scratch/mathlib-lean4-workspace/Stage8GramDeterminantCore.lean`
(9 theorems, zero `sorry`, zero custom axioms).

**Verification:** `ibw-compiler` query `STAGE8-GRAM-02`, `PROVE`, verdict `KERNEL_CHECKED`, exit 0,
source SHA-256 `429883a5e93ffda501f3ef564ecd09578db449797cd305a9eed8de62b5febc2f`,
output digest `bd3d88878a1576cf1e60875da77631c619e6eeb39c67942bc57b3fe127f0254f`.
All 9 theorems depend only on `[propext, Classical.choice, Quot.sound]`
(`stage8_adjoint_comp_eq_conj_smul` uses only `[propext, Quot.sound]`).

## 1. What Stage 8 kernel-checks

| Theorem | Upstream source | Content |
|---|---|---|
| `stage8_det_conj_gram_recombine` (S8-1) | `OneDeterminant.lean:143-144` | `det (σ(M') * (G * Mᵀ)) = σ(det M') * det G * det M` — determinant of the pairing matrix of two recombined families |
| `stage8_adjoint_comp_eq_conj_smul` (S8-2) | `LiftVolumeHeight.lean:31-32` | `uᴴ * gl = γ • A → glᴴ * u = star γ • Aᴴ` |
| `stage8_det_gram_conj_smul` (S8-3) | `LiftVolumeHeight.lean:113-115` (use site) | Gram determinant of `star γ • Aᴴ` is `(γ * star γ)^card r * (det A * star (det A))` |
| `stage8_det_compressedGram_core` (S8-4) | `LiftVolumeHeight.lean:35-37` | `P * C = k • (Bᴴ * B) → det P * det C = k^card r * (star (det B) * det B)` |
| `stage8_det_compressedGramOp` (S8-5) | `LiftVolumeHeight.lean:35-37` | `(uᴴu) * C = k • (uᴴ gl (glᴴ u)) → det (uᴴu) * det C = k^card r * det ((glᴴu)ᴴ (glᴴu))` |
| `stage8_local_gram_bound` (S8-6) | `OneDeterminant.lean:148-149` | `q*d*p ≤ 1`, `exp(-e) s^k ≤ p`, `exp(-e) t^k ≤ q` ⟹ `d ≤ exp(2e) ((st)⁻¹)^k` |
| `stage8_one_determinant_local` (S8-7) | `OneDeterminant.lean:141-149` | S8-1 + S8-6 for a multiplicative `v : R →*₀ ℝ`: `v (det G) ≤ exp(2e) ((v γ · v (σ γ))⁻¹)^k` |
| `stage8_one_determinant_padic_clause` (S8-8) | `OneDeterminant.lean:138-139` | `v (det G * (γ * σ γ)^k) ≤ exp(2e)` — the local clause of `HeightLe` |
| `stage8_one_determinant_height_budget` (S8-9) | `OneDeterminant.lean:136,139` | `α + ∑_{l∈U} 2 e l + k·gU ≤ α + 2δ + k·g` |

## 2. How the simplification maps to upstream

* **`one_determinant`.** Upstream chooses, at each place `ι` with embedding `j`, recombination
  matrices `m` for `j` and for `j ∘ conj`; the pairing matrix `conj(m') · gram · mᵀ` is `j`-integral
  (`IsIntMatrix.det_mem`), so its determinant has `‖j ·‖ ≤ 1`. S8-1 factors that determinant, S8-6
  turns integrality plus the lower bounds `exp(-e)·‖j γ‖^k ≤ ‖j (det m)‖` into the bound on the
  twisted Gram determinant, S8-8 packages it as the `p`-adic clause with exponent `2e`, and S8-9
  is the bookkeeping giving the final height `α + 2δ + k·g`.
* **`det_compressedGramOp`.** Upstream proves
  `normDet(u)² · det(k • pr_L ∘ gl ∘ gl*|_L) = k^(dim L) · normDet(gl* ∘ u)²` for `L = range u`.
  In the coordinates given by the columns of `u`, the operator has a matrix `C` with
  `(uᴴu) C = k • uᴴ gl glᴴ u`; **conditional on that assumed relation**, S8-5 is the upstream
  identity with `normDet(·)² = det((·)ᴴ(·))`. All operator-theoretic content (the projection, the
  existence of `C`, `normDet_comp`) sits in the assumed relation; S8-5 itself is `det` applied to
  it. S8-4 is the same step for square `B` and is equally thin.
* **`adjoint_comp_eq_conj_smul`.** S8-2 is the literal matrix form. S8-3 is a **square-only**
  companion: upstream `A` is a non-square surjection, and `LiftVolumeHeight.lean:113-115` use the
  substitution together with a non-vanishing argument, not a `det A · star (det A)` factorisation.
  Only the scalar pull-out `(γ · star γ)^n` of S8-3 has an upstream counterpart (L123-125).

## 3. Honest scope

This stage is the **algebraic core** only. Not re-proved here, and still upstream-only:

* the identification `normDet² = det gram` on inner product spaces (`normDet_sq_eq_det_gram`,
  `normDet_comp_of_finrank_eq`) and the existence of the coordinate matrix `C` via the orthogonal
  projection onto `range u`;
* the actual `p`-adic embeddings `ℂ →+* ℂ_l` (modelled by an arbitrary `v : R →*₀ ℝ`, with complex
  conjugation modelled by an arbitrary ring endomorphism `σ`);
* integrality of the pairing matrix (hypothesis `hint`, upstream `IsIntMatrix.det_mem` + `w`) and
  the entrywise identity `star_dotProduct_gram_mulVec` identifying `σ(M') G Mᵀ` as that matrix —
  both are assumed, not proved;
* S8-3 and S8-4 are stated for square matrices only, while upstream `A` is non-square;
* S8-9 is plain bookkeeping: it does not model the `∀ᶠ M` / prime-filtered sum of `HeightLe`, and
  its `gU ≤ g` hypothesis stands in for the unmodelled `HeightLe.mul` / `HeightLe.pow` step;
* the assembly into `HeightLe` proper (Stage 4's `HeightSystem`), including the archimedean clause
  `hα` and the `HeightLe.mul` / `HeightLe.pow` step with `hγ`;
* the arithmetic lemmas of `LiftVolumeHeight.lean` L44-127 (`norm_det_compressedGramOp_padic_le`,
  `norm_det_compressedGramOp_arch_le`, `heightLe_liftVolume_ratio`).

Stage 8 therefore does not by itself discharge Boxes #7/#8; it kernel-checks the determinant
identities and the local inequality those boxes rest on.
