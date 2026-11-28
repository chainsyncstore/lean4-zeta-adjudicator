import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Stage 8: Gram-Determinant & Height-Assembly Core (Boxes #7 & #8)

This file extracts and simplifies the linear-algebraic determinant core of two lemmas of
`lsernau/grh-lean` (`grh-compact/src`):

* `New/Heights/OneDeterminant.lean:124-149` (`one_determinant`), and
* `New/Rows/LiftVolumeHeight.lean:24-38` (`compressedGramOp`, `adjoint_comp_eq_conj_smul`,
  `det_compressedGramOp`),

into clean Lean 4.15.0 + Mathlib. Operators on finite-dimensional inner product spaces are replaced
by their matrices over an arbitrary commutative star ring `R`, squared volumes (`normDet ^ 2`) by
Gram determinants `det (Bᴴ * B)`, and the absolute value `‖j ·‖` attached to an embedding
`j : ℂ →+* ℂ_l` by an arbitrary multiplicative map `v : R →*₀ ℝ`.

This is the algebraic core only: the analytic identifications (`normDet_sq_eq_det_gram`,
orthogonal projections, the `HeightLe` product formula of Stage 4) are not re-proved here.

Zero `sorry`, zero custom axioms.
-/

namespace Stage8GramDeterminantCore

open Matrix

/- ============================================================================
   SECTION 1: GRAM RECOMBINATION DETERMINANT (`OneDeterminant.lean:141-144`)
   ============================================================================ -/

/-- Theorem S8-1 (Gram recombination, `OneDeterminant.lean:143-144`):
    the matrix `N = σ(M') * G * Mᵀ` of pairings of the recombined families
    (`star_dotProduct_gram_mulVec`) has determinant `σ(det M') * det G * det M`. -/
theorem stage8_det_conj_gram_recombine {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (σ : R →+* R) (M' G M : Matrix n n R) :
    det (σ.mapMatrix M' * (G * Mᵀ)) = σ (det M') * det G * det M := by
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, mul_assoc]

/- ============================================================================
   SECTION 2: ADJOINT INTERTWINING & COMPRESSED GRAM OPERATOR
   (`LiftVolumeHeight.lean:24-38`)
   ============================================================================ -/

/-- Theorem S8-2 (`Data.adjoint_comp_eq_conj_smul`, `LiftVolumeHeight.lean:31-32`):
    if `uᴴ * gl = γ • A` then `glᴴ * u = star γ • Aᴴ`. -/
theorem stage8_adjoint_comp_eq_conj_smul {R m r t : Type*} [CommRing R] [StarRing R]
    [Fintype m] (u : Matrix m r R) (gl : Matrix m t R) (A : Matrix r t R) (γ : R)
    (h : uᴴ * gl = γ • A) : glᴴ * u = star γ • Aᴴ := by
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul] at h'
  exact h'

/-- Theorem S8-3 (Gram determinant of the intertwined map, used at `LiftVolumeHeight.lean:113-115`):
    for square `A`, the Gram determinant of `star γ • Aᴴ` is
    `(γ * star γ) ^ card r * (det A * star (det A))`. -/
theorem stage8_det_gram_conj_smul {R r : Type*} [CommRing R] [StarRing R]
    [Fintype r] [DecidableEq r] (A : Matrix r r R) (γ : R) :
    det ((star γ • Aᴴ)ᴴ * (star γ • Aᴴ)) =
      (γ * star γ) ^ Fintype.card r * (det A * star (det A)) := by
  rw [conjTranspose_smul, star_star, conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, det_smul, det_mul, det_conjTranspose]

/-- Theorem S8-4 (determinant core of `Data.det_compressedGramOp`, square case):
    if `P * C = k • (Bᴴ * B)` then `det P * det C = k ^ card r * (star (det B) * det B)`. -/
theorem stage8_det_compressedGram_core {R r : Type*} [CommRing R] [StarRing R]
    [Fintype r] [DecidableEq r] (P C B : Matrix r r R) (k : R)
    (h : P * C = k • (Bᴴ * B)) :
    det P * det C = k ^ Fintype.card r * (star (det B) * det B) := by
  rw [← det_mul, h, det_smul, det_mul, det_conjTranspose]

/-- Theorem S8-5 (`Data.det_compressedGramOp`, `LiftVolumeHeight.lean:35-37`):
    let `u : m × r` have Gram matrix `uᴴ * u` (squared volume `normDet u ^ 2 = det (uᴴ * u)`) and
    let `C` be the matrix, in the coordinates given by the columns of `u`, of the compressed Gram
    operator `z ↦ k • pr_L (gl (glᴴ z))` on `L = range u`, i.e. `u * C = k • pr_L (gl * glᴴ * u)`,
    which after applying `uᴴ` reads `(uᴴ * u) * C = k • (uᴴ * gl * (glᴴ * u))`. Then
    `det (uᴴ * u) * det C = k ^ card r * det ((glᴴ * u)ᴴ * (glᴴ * u))`. -/
theorem stage8_det_compressedGramOp {R m r t : Type*} [CommRing R] [StarRing R]
    [Fintype m] [Fintype r] [Fintype t] [DecidableEq r]
    (u : Matrix m r R) (gl : Matrix m t R) (C : Matrix r r R) (k : R)
    (h : (uᴴ * u) * C = k • (uᴴ * gl * (glᴴ * u))) :
    det (uᴴ * u) * det C = k ^ Fintype.card r * det ((glᴴ * u)ᴴ * (glᴴ * u)) := by
  have hB : (glᴴ * u)ᴴ * (glᴴ * u) = uᴴ * gl * (glᴴ * u) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hB, ← det_mul, h, det_smul]

/- ============================================================================
   SECTION 3: LOCAL HEIGHT ASSEMBLY OF `one_determinant`
   (`OneDeterminant.lean:136-149`)
   ============================================================================ -/

/-- Theorem S8-6 (local size-versus-divisibility inequality, `OneDeterminant.lean:148-149`):
    if `q * d * p ≤ 1` (integrality of the recombined Gram determinant) while
    `exp (-e) * s ^ k ≤ p` and `exp (-e) * t ^ k ≤ q` (the recombination matrices are not too
    divisible), then `d ≤ exp (2 * e) * ((s * t)⁻¹) ^ k`. -/
theorem stage8_local_gram_bound {d p q s t e : ℝ} (k : ℕ) (hd : 0 ≤ d) (hs : 0 < s) (ht : 0 < t)
    (hp : Real.exp (-e) * s ^ k ≤ p) (hq : Real.exp (-e) * t ^ k ≤ q)
    (hint : q * d * p ≤ 1) :
    d ≤ Real.exp (2 * e) * ((s * t)⁻¹) ^ k := by
  have hE : 0 < Real.exp e := Real.exp_pos e
  have hEi : Real.exp (-e) = (Real.exp e)⁻¹ := Real.exp_neg e
  have hE2 : Real.exp (2 * e) = Real.exp e * Real.exp e := by rw [two_mul, Real.exp_add]
  have hS : 0 < s ^ k := pow_pos hs k
  have hT : 0 < t ^ k := pow_pos ht k
  have ha : 0 < Real.exp (-e) * s ^ k := mul_pos (Real.exp_pos _) hS
  have hb : 0 < Real.exp (-e) * t ^ k := mul_pos (Real.exp_pos _) hT
  have hq0 : 0 ≤ q := le_trans hb.le hq
  have h1 : Real.exp (-e) * t ^ k * d * (Real.exp (-e) * s ^ k) ≤ q * d * p :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hd) hp ha.le (mul_nonneg hq0 hd)
  have h2 : Real.exp (-e) * t ^ k * d * (Real.exp (-e) * s ^ k) ≤ 1 := le_trans h1 hint
  have hX : 0 < (s * t) ^ k := pow_pos (mul_pos hs ht) k
  have h3 : Real.exp e * (Real.exp e)⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  have key : d * (s * t) ^ k =
      Real.exp e * Real.exp e * (Real.exp (-e) * t ^ k * d * (Real.exp (-e) * s ^ k)) := by
    rw [hEi, mul_pow]
    calc d * (s ^ k * t ^ k)
        = (Real.exp e * (Real.exp e)⁻¹) * (Real.exp e * (Real.exp e)⁻¹) *
            (d * (s ^ k * t ^ k)) := by rw [h3]; ring
      _ = Real.exp e * Real.exp e *
            ((Real.exp e)⁻¹ * t ^ k * d * ((Real.exp e)⁻¹ * s ^ k)) := by ring
  have hdX : d * (s * t) ^ k ≤ Real.exp e * Real.exp e := by
    have h4 : Real.exp e * Real.exp e *
        (Real.exp (-e) * t ^ k * d * (Real.exp (-e) * s ^ k)) ≤ Real.exp e * Real.exp e * 1 :=
      mul_le_mul_of_nonneg_left h2 (mul_pos hE hE).le
    rw [mul_one] at h4
    rw [key]
    exact h4
  rw [hE2, inv_pow]
  calc d = d * (s * t) ^ k * ((s * t) ^ k)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hX.ne', mul_one]
    _ ≤ Real.exp e * Real.exp e * ((s * t) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right hdX (inv_nonneg.mpr hX.le)

/-- Theorem S8-7 (`one_determinant` at one place, `OneDeterminant.lean:141-149`):
    let `v` be a multiplicative absolute value (the model of `‖j ·‖`), `σ` complex conjugation,
    `G` the twisted Gram matrix and `M`, `M'` the recombination matrices for `j` and `j ∘ conj`.
    If the recombined Gram matrix `σ(M') * G * Mᵀ` has `v`-integral determinant and
    `exp (-e) * v γ ^ k ≤ v (det M)`, `exp (-e) * v (σ γ) ^ k ≤ v (σ (det M'))`, then
    `v (det G) ≤ exp (2 * e) * ((v γ * v (σ γ))⁻¹) ^ k`. -/
theorem stage8_one_determinant_local {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (σ : R →+* R) (v : R →*₀ ℝ) (hv : ∀ x, 0 ≤ v x) (M' G M : Matrix n n R) (γ : R) (k : ℕ)
    {e : ℝ} (hγ : 0 < v γ) (hγ' : 0 < v (σ γ))
    (hM : Real.exp (-e) * v γ ^ k ≤ v (det M))
    (hM' : Real.exp (-e) * v (σ γ) ^ k ≤ v (σ (det M')))
    (hint : v (det (σ.mapMatrix M' * (G * Mᵀ))) ≤ 1) :
    v (det G) ≤ Real.exp (2 * e) * ((v γ * v (σ γ))⁻¹) ^ k := by
  rw [stage8_det_conj_gram_recombine, _root_.map_mul, _root_.map_mul] at hint
  exact stage8_local_gram_bound k (hv _) hγ hγ' hM hM' hint

/-- Theorem S8-8 (the `p`-adic clause of `HeightLe` for `one_determinant`,
    `OneDeterminant.lean:138-139`): under the hypotheses of S8-7, the family member
    `det G * (γ * σ γ) ^ k` has local size at most `exp (2 * e)`. -/
theorem stage8_one_determinant_padic_clause {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (σ : R →+* R) (v : R →*₀ ℝ) (hv : ∀ x, 0 ≤ v x) (M' G M : Matrix n n R)
    (γ : R) (k : ℕ) {e : ℝ} (hγ : 0 < v γ) (hγ' : 0 < v (σ γ))
    (hM : Real.exp (-e) * v γ ^ k ≤ v (det M))
    (hM' : Real.exp (-e) * v (σ γ) ^ k ≤ v (σ (det M')))
    (hint : v (det (σ.mapMatrix M' * (G * Mᵀ))) ≤ 1) :
    v (det G * (γ * σ γ) ^ k) ≤ Real.exp (2 * e) := by
  have h := stage8_one_determinant_local σ v hv M' G M γ k hγ hγ' hM hM' hint
  have hX : 0 < (v γ * v (σ γ)) ^ k := pow_pos (mul_pos hγ hγ') k
  rw [inv_pow] at h
  rw [_root_.map_mul, map_pow, _root_.map_mul]
  calc v (det G) * (v γ * v (σ γ)) ^ k
      ≤ Real.exp (2 * e) * ((v γ * v (σ γ)) ^ k)⁻¹ * (v γ * v (σ γ)) ^ k :=
        mul_le_mul_of_nonneg_right h hX.le
    _ = Real.exp (2 * e) := by rw [mul_assoc, inv_mul_cancel₀ hX.ne', mul_one]

/-- Theorem S8-9 (height budget of `one_determinant`, `OneDeterminant.lean:136,139`):
    if all finite sums of the local exponents `e` are at most `δ`, the doubled exponents `2 * e`
    together with the archimedean size `α` and `k` copies of a height `gU ≤ g` stay within
    `α + 2 * δ + k * g`. -/
theorem stage8_one_determinant_height_budget {α δ g gU : ℝ} (k : ℕ) (e : ℕ → ℝ)
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ) (hg : gU ≤ g) (U : Finset ℕ) :
    α + ∑ l ∈ U, 2 * e l + k * gU ≤ α + 2 * δ + k * g := by
  rw [← Finset.mul_sum]
  have h1 := he U
  have h2 : (k : ℝ) * gU ≤ k * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg k)
  linarith

end Stage8GramDeterminantCore
