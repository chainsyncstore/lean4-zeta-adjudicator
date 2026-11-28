import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 5 (Path B — Closing Box #3): Concrete Product Formula, Behrend Sets & Class-Group Pigeonhole

This file closes **Box #3** of our Tier 1 black-box inventory from `lsernau/grh-lean` (`grh-compact`):
1. **Concrete $\mathbb{Q}$ Logarithmic Product Formula** (`New/Heights/Heights.lean:28-30`):
   `log |q| + ∑_{p < M, p prime} log |q|_p = 0` for every nonzero rational `q : ℚ` with
   `max q.num.natAbs q.den < M`.
2. **Behrend's Sphere Pigeonhole & Generalized 3-Term-Free Construction** (`New/Data/DataExist.lean:20-36`):
   - `stage5_behrend_exists_large_sphere`: sphere of cardinality `≥ M^n / (n * M^2)`.
   - `stage5_behrend_sphere_no_linear_relation`: strict convexity forbids `(i + a) v = i w + a u` for `u ≠ v`.
   - `stage5_behrend_base_expansion_inj`: base-`B` expansion is injective on `{0, ..., M-1}^n` for `M ≤ B`.
3. **Class-Group Pigeonhole** (`New/Data/DataExist.lean:41-45`):
   - `stage5_class_group_pigeonhole`: among `|G| + 1` inverse pairs `(I_i, J_i)` in a finite commutative
     group `G`, there exist `i ≠ j` with `I_i * J_j = 1`.

Zero `sorry`, zero custom axioms.
-/

namespace Stage5Box3Elementary

open Real Finset

/- ============================================================================
   SECTION 1: CONCRETE RATIONAL LOGARITHMIC PRODUCT FORMULA (`Heights.lean:28-30`)
   ============================================================================ -/

/-- Elementary `p`-adic valuation on `ℕ` (multiplicity of `p` dividing `n`, `0` if `p ≤ 1` or `n = 0`). -/
def natVp (p n : ℕ) : ℕ :=
  if h : 1 < p ∧ 0 < n ∧ p ∣ n then
    1 + natVp p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

lemma natVp_one (p : ℕ) : natVp p 1 = 0 := by
  unfold natVp
  split_ifs with h
  · have hle : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one h.2.2
    omega
  · rfl

lemma natVp_mul_self {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) :
    natVp p (p * m) = 1 + natVp p m := by
  conv_lhs => unfold natVp
  have hcond : 1 < p ∧ 0 < p * m ∧ p ∣ p * m :=
    ⟨hp.one_lt, mul_pos hp.pos hm, dvd_mul_right p m⟩
  rw [dif_pos hcond, Nat.mul_div_cancel_left m hp.pos]

lemma natVp_mul_prime_ne {p q m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    natVp p (q * m) = natVp p m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [natVp]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
      have hdvd_iff : p ∣ q * m ↔ p ∣ m := hcop.dvd_mul_left
      conv_lhs => unfold natVp
      conv_rhs => unfold natVp
      by_cases hd : p ∣ m
      · have h1 : 1 < p ∧ 0 < q * m ∧ p ∣ q * m :=
          ⟨hp.one_lt, mul_pos hq.pos hmpos, hdvd_iff.mpr hd⟩
        have h2 : 1 < p ∧ 0 < m ∧ p ∣ m := ⟨hp.one_lt, hmpos, hd⟩
        rw [dif_pos h1, dif_pos h2]
        have hdiv : q * m / p = q * (m / p) := Nat.mul_div_assoc q hd
        rw [hdiv, ih (m / p) (Nat.div_lt_self hmpos hp.one_lt)]
      · have h1 : ¬ (1 < p ∧ 0 < q * m ∧ p ∣ q * m) := fun h => hd (hdvd_iff.mp h.2.2)
        have h2 : ¬ (1 < p ∧ 0 < m ∧ p ∣ m) := fun h => hd h.2.2
        rw [dif_neg h1, dif_neg h2]

/-- Theorem B3-1 (Fundamental Theorem of Arithmetic in Logarithms):
    For every positive natural number `n > 0` and any `M > n`,
    `Real.log n = ∑_{p < M, p prime} natVp p n * Real.log p`. -/
theorem stage5_nat_log_eq_sum_prime_val :
    ∀ n : ℕ, 0 < n → ∀ M : ℕ, n < M →
      Real.log (n : ℝ) = ∑ p ∈ (Finset.range M).filter Nat.Prime, (natVp p n : ℝ) * Real.log (p : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnpos M hnM
    by_cases hn1 : n = 1
    · subst hn1
      simp [natVp_one]
    · set q := n.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hn1
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq_le : q ≤ n := Nat.le_of_dvd hnpos hq_dvd
      have hq_lt_M : q < M := lt_of_le_of_lt hq_le hnM
      set m := n / q
      have hqm : q * m = n := Nat.mul_div_cancel' hq_dvd
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hqm
        omega
      have hm_lt_n : m < n := Nat.div_lt_self hnpos hq_prime.one_lt
      have hm_lt_M : m < M := lt_trans hm_lt_n hnM
      have hih := ih m hm_lt_n hm_pos M hm_lt_M
      have hlog_split : Real.log (n : ℝ) = Real.log (q : ℝ) + Real.log (m : ℝ) := by
        rw [← hqm, Nat.cast_mul,
          Real.log_mul (Nat.cast_ne_zero.mpr hq_prime.ne_zero) (Nat.cast_ne_zero.mpr (ne_of_gt hm_pos))]
      rw [hlog_split, hih]
      have hq_mem : q ∈ (Finset.range M).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt_M, hq_prime⟩
      rw [← Finset.add_sum_erase _ _ hq_mem]
      symm
      rw [← Finset.add_sum_erase _ _ hq_mem]
      have hq_term : (natVp q n : ℝ) * Real.log (q : ℝ) =
          Real.log (q : ℝ) + (natVp q m : ℝ) * Real.log (q : ℝ) := by
        rw [← hqm, natVp_mul_self hq_prime hm_pos]
        push_cast
        ring
      have hrest :
          ∑ p ∈ ((Finset.range M).filter Nat.Prime).erase q, (natVp p n : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ ((Finset.range M).filter Nat.Prime).erase q, (natVp p m : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hne : p ≠ q := (Finset.mem_erase.mp hp).1
        have hp_prime : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
        rw [← hqm, natVp_mul_prime_ne hp_prime hq_prime hne]
      rw [hq_term, hrest]
      ring

/-- Exact `p`-adic norm of a rational `q : ℚ`: `|q|_p = p^(v_p(den) - v_p(|num|))` for `q ≠ 0`. -/
noncomputable def ratPadicNorm (p : ℕ) (q : ℚ) : ℝ :=
  if q = 0 then 0 else (p : ℝ) ^ ((natVp p q.den : ℤ) - (natVp p q.num.natAbs : ℤ))

/-- Theorem B3-2 (Concrete $\mathbb{Q}$ Logarithmic Product Formula, `Heights.lean:28-30`):
    For every nonzero rational `q : ℚ` and every `M > max q.num.natAbs q.den`,
    `log |q| + ∑_{p < M, p prime} log |q|_p = 0`. -/
theorem stage5_rat_log_product_formula {M : ℕ} {q : ℚ} (hq : q ≠ 0)
    (hM : max q.num.natAbs q.den < M) :
    Real.log |(q : ℝ)| +
      ∑ p ∈ (Finset.range M).filter Nat.Prime, Real.log (ratPadicNorm p q) = 0 := by
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnum_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum_ne
  have hden_pos : 0 < q.den := q.pos
  have hnum_lt_M : q.num.natAbs < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hden_lt_M : q.den < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hq_abs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (a := (q.den : ℝ)) (Nat.cast_pos.mpr hden_pos)]
    congr 1
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hlog_q : Real.log |(q : ℝ)| = Real.log (q.num.natAbs : ℝ) - Real.log (q.den : ℝ) := by
    rw [hq_abs, Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt hnum_pos))
      (Nat.cast_ne_zero.mpr (ne_of_gt hden_pos))]
  have hlog_num := stage5_nat_log_eq_sum_prime_val q.num.natAbs hnum_pos M hnum_lt_M
  have hlog_den := stage5_nat_log_eq_sum_prime_val q.den hden_pos M hden_lt_M
  have hpadic_sum :
      ∑ p ∈ (Finset.range M).filter Nat.Prime, Real.log (ratPadicNorm p q) =
      ∑ p ∈ (Finset.range M).filter Nat.Prime,
        ((natVp p q.den : ℝ) - (natVp p q.num.natAbs : ℝ)) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    unfold ratPadicNorm
    rw [if_neg hq, Real.log_zpow]
    push_cast
    rfl
  rw [hlog_q, hlog_num, hlog_den, hpadic_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro p _
  ring

/- ============================================================================
   SECTION 2: BEHREND'S SPHERE PIGEONHOLE & 3-TERM-FREE SETS (`DataExist.lean:20-36`)
   ============================================================================ -/

/-- The `n`-dimensional integer box `{0, ..., M - 1}^n`. -/
def behrendBox (n M : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.range M)

/-- Squared Euclidean norm `∑_{l : Fin n} (v l)^2`. -/
def sqNorm {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  ∑ l : Fin n, (v l) ^ 2

/-- The Behrend sphere of squared radius `k` inside `behrendBox n M`. -/
def behrendSphere (n M k : ℕ) : Finset (Fin n → ℕ) :=
  (behrendBox n M).filter (fun v => sqNorm v = k)

lemma card_behrendBox (n M : ℕ) : (behrendBox n M).card = M ^ n := by
  unfold behrendBox
  rw [Fintype.card_piFinset]
  simp

lemma sqNorm_lt_of_mem_behrendBox {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {v : Fin n → ℕ} (hv : v ∈ behrendBox n M) :
    sqNorm v < n * M ^ 2 := by
  unfold sqNorm
  have hle : ∀ l : Fin n, (v l) ^ 2 < M ^ 2 := by
    intro l
    have hl : v l < M := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hv) l)
    have hsq : v l * v l < M * M := Nat.mul_lt_mul'' hl hl
    simpa [sq] using hsq
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  calc
    ∑ l : Fin n, (v l) ^ 2 < ∑ _l : Fin n, M ^ 2 := Finset.sum_lt_sum_of_nonempty hne (fun l _ => hle l)
    _ = n * M ^ 2 := by simp

/-- Theorem B3-3 (`Behrend.exists_large_sphere`, `DataExist.lean:23`):
    For `n > 0` and `M > 0`, some sphere `behrendSphere n M k` (`k < n * M²`) has cardinality
    at least `M^n / (n * M²)`. -/
theorem stage5_behrend_exists_large_sphere (n M : ℕ) (hn : 0 < n) (hM : 0 < M) :
    ∃ k < n * M ^ 2, ((M : ℝ) ^ n / ((n : ℝ) * (M : ℝ) ^ 2)) ≤ ((behrendSphere n M k).card : ℝ) := by
  have hsum :
      ∑ k ∈ Finset.range (n * M ^ 2), (behrendSphere n M k).card = (behrendBox n M).card := by
    unfold behrendSphere
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    refine Finset.card_congr (fun v _ => v) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).1
    · intro _ _ _ _ h; exact h
    · intro v hv
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, Finset.mem_range.mpr (sqNorm_lt_of_mem_behrendBox hn hM hv)⟩, rfl⟩
  by_contra hnone
  push_neg at hnone
  have hlt :
      ∑ k ∈ Finset.range (n * M ^ 2), ((behrendSphere n M k).card : ℝ) <
      ∑ _k ∈ Finset.range (n * M ^ 2), ((M : ℝ) ^ n / ((n : ℝ) * (M : ℝ) ^ 2)) := by
    have hne : (Finset.range (n * M ^ 2)).Nonempty := by
      refine ⟨0, Finset.mem_range.mpr (mul_pos hn (sq_pos_of_pos hM))⟩
    exact Finset.sum_lt_sum_of_nonempty hne (fun k hk => hnone k (Finset.mem_range.mp hk))
  have hden_ne : (n : ℝ) * (M : ℝ) ^ 2 ≠ 0 := by positivity
  have hrhs :
      ∑ _k ∈ Finset.range (n * M ^ 2), ((M : ℝ) ^ n / ((n : ℝ) * (M : ℝ) ^ 2)) = (M : ℝ) ^ n := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp [hden_ne]
  have hlhs :
      ∑ k ∈ Finset.range (n * M ^ 2), ((behrendSphere n M k).card : ℝ) = (M : ℝ) ^ n := by
    rw [← Nat.cast_sum, hsum, card_behrendBox]
    push_cast
    rfl
  linarith

/-- Theorem B3-4 (Behrend–Shapira Strict Convexity on a Sphere, `DataExist.lean:29-36`):
    If `u, v, w` lie on the same sphere `sqNorm u = sqNorm v = sqNorm w = k` and satisfy the
    positive-weight affine relation `(i + a) * v l = i * w l + a * u l` (`0 < i`, `0 < a`)
    coordinatewise, then `u = v`. -/
theorem stage5_behrend_sphere_no_linear_relation {n k i a : ℕ} (hi : 0 < i) (ha : 0 < a)
    {u v w : Fin n → ℕ}
    (hu : sqNorm u = k) (hv : sqNorm v = k) (hw : sqNorm w = k)
    (hrel : ∀ l : Fin n, (i + a) * v l = i * w l + a * u l) :
    u = v := by
  have hpoint : ∀ l : Fin n,
      (((i : ℤ) + a) * ((a : ℤ) * ((u l : ℤ) - (v l : ℤ)) ^ 2 + (i : ℤ) * (v l : ℤ) ^ 2)) =
      (i : ℤ) * ((i : ℤ) * (w l : ℤ) ^ 2 + (a : ℤ) * (u l : ℤ) ^ 2) := by
    intro l
    have hrl : ((i : ℤ) + a) * (v l : ℤ) = (i : ℤ) * (w l : ℤ) + (a : ℤ) * (u l : ℤ) := by
      exact_mod_cast hrel l
    have hiw : (i : ℤ) * (w l : ℤ) = ((i : ℤ) + a) * (v l : ℤ) - (a : ℤ) * (u l : ℤ) := by
      linarith
    have hsq : ((i : ℤ) * (w l : ℤ)) ^ 2 =
        (((i : ℤ) + a) * (v l : ℤ) - (a : ℤ) * (u l : ℤ)) ^ 2 := by
      rw [hiw]
    linarith
  have hsum_eq :
      ∑ l : Fin n, (((i : ℤ) + a) * ((a : ℤ) * ((u l : ℤ) - (v l : ℤ)) ^ 2 + (i : ℤ) * (v l : ℤ) ^ 2)) =
      ∑ l : Fin n, ((i : ℤ) * ((i : ℤ) * (w l : ℤ) ^ 2 + (a : ℤ) * (u l : ℤ) ^ 2)) :=
    Finset.sum_congr rfl (fun l _ => hpoint l)
  have hsu : ∑ l : Fin n, (u l : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast hu
  have hsv : ∑ l : Fin n, (v l : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast hv
  have hsw : ∑ l : Fin n, (w l : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast hw
  have hdist0 :
      ((i : ℤ) + a) * (a : ℤ) * (∑ l : Fin n, ((u l : ℤ) - (v l : ℤ)) ^ 2) = 0 := by
    have hlhs :
        ∑ l : Fin n, (((i : ℤ) + a) * ((a : ℤ) * ((u l : ℤ) - (v l : ℤ)) ^ 2 + (i : ℤ) * (v l : ℤ) ^ 2)) =
        ((i : ℤ) + a) * (a : ℤ) * (∑ l : Fin n, ((u l : ℤ) - (v l : ℤ)) ^ 2) +
          ((i : ℤ) + a) * (i : ℤ) * (k : ℤ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsv]
      ring
    have hrhs :
        ∑ l : Fin n, ((i : ℤ) * ((i : ℤ) * (w l : ℤ) ^ 2 + (a : ℤ) * (u l : ℤ) ^ 2)) =
        ((i : ℤ) + a) * (i : ℤ) * (k : ℤ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsw, hsu]
      ring
    linarith
  have hcoeff_ne : ((i : ℤ) + a) * (a : ℤ) ≠ 0 := by positivity
  have hsum0 : ∑ l : Fin n, ((u l : ℤ) - (v l : ℤ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hdist0).resolve_left hcoeff_ne
  funext l
  have hterm0 : ((u l : ℤ) - (v l : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 l (Finset.mem_univ l)
  have hsub0 : (u l : ℤ) - (v l : ℤ) = 0 := sq_eq_zero_iff.mp hterm0
  omega

/-- Base-`B` digit expansion of a vector `v : Fin n → ℕ`. -/
def baseExpand {n : ℕ} (B : ℕ) (v : Fin n → ℕ) : ℕ :=
  ∑ l : Fin n, v l * B ^ l.1

/-- Theorem B3-5 (Injectivity of Base-`B` Expansion on `behrendBox n M` for `M ≤ B`):
    Underpins the embedding of `behrendSphere n M k` into `{c * g^e}` in `DataExist.lean:24-28`. -/
theorem stage5_behrend_base_expansion_inj :
    ∀ (n : ℕ) {M B : ℕ}, M ≤ B →
      ∀ u v : Fin n → ℕ, (∀ l, u l < M) → (∀ l, v l < M) →
        baseExpand B u = baseExpand B v → u = v := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ u v _ _ _
    funext l
    exact Fin.elim0 l
  | succ m ih =>
    intro M B hMB u v hu hv heq
    have hsplit : ∀ w : Fin (m + 1) → ℕ,
        baseExpand B w = w 0 + B * baseExpand B (fun l : Fin m => w l.succ) := by
      intro w
      unfold baseExpand
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hsplit u, hsplit v] at heq
    have hu0 : u 0 < B := lt_of_lt_of_le (hu 0) hMB
    have hv0 : v 0 < B := lt_of_lt_of_le (hv 0) hMB
    have h0 : u 0 = v 0 := by
      have hmod := congrArg (· % B) heq
      dsimp only at hmod
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hu0, Nat.mod_eq_of_lt hv0] at hmod
      exact hmod
    have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hu0
    have htail_eq :
        baseExpand B (fun l : Fin m => u l.succ) = baseExpand B (fun l : Fin m => v l.succ) := by
      have h1 : B * baseExpand B (fun l : Fin m => u l.succ) =
          B * baseExpand B (fun l : Fin m => v l.succ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hBpos h1
    have htail := ih hMB (fun l => u l.succ) (fun l => v l.succ)
      (fun l => hu l.succ) (fun l => hv l.succ) htail_eq
    funext l
    refine Fin.cases h0 (fun j => congrFun htail j) l

/- ============================================================================
   SECTION 3: CLASS-GROUP PIGEONHOLE (`DataExist.lean:41-45`)
   ============================================================================ -/

/-- Theorem B3-6 (`exists_mul_principal`, `DataExist.lean:41-45`):
    In any finite commutative group `G` (modeling `ClassGroup K` of order `h = Fintype.card G`),
    given `h + 1` pairs `(I_i, J_i)` with every `I_i * J_i = 1`, there exist `i ≠ j` with
    `I_i * J_j = 1`. -/
theorem stage5_class_group_pigeonhole {G : Type*} [CommGroup G] [Fintype G]
    (I J : Fin (Fintype.card G + 1) → G)
    (hprod : ∀ i, I i * J i = 1) :
    ∃ i j, i ≠ j ∧ I i * J j = 1 := by
  have hlt : Fintype.card G < Fintype.card (Fin (Fintype.card G + 1)) := by
    simp
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt I hlt
  exact ⟨i, j, hij, by rw [hEq, hprod j]⟩

end Stage5Box3Elementary
