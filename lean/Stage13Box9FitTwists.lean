import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 13: Fit Twists — Prime-Budget Summation (Box #9)

This file extracts and simplifies the summation core of
`grh-compact/src/New/Selmer/FitTwistsExist.lean` (`exists_isFitFamily`): the local budgets, which
are valuations of fixed integers times `log l`, sum over any finite set of primes to at most the
logarithms of those integers, so the two halves of the row budget fit inside `Data.B₀`.

This is the summation arithmetic only: the Selmer groups, twists, rows and denominators are not
re-proved here.

Zero `sorry`, zero custom axioms.
-/

namespace Stage13Box9FitTwists

open Finset

/-- Theorem S13-0 (auxiliary): a natural number coprime to every factor is coprime to the
    product. -/
theorem stage13_coprime_prod {ι : Type*} (x : ℕ) (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Nat.Coprime x (f i)) : Nat.Coprime x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.Coprime.mul_right (h a (Finset.mem_insert_self a t))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Theorem S13-1 (coprime prime powers, behind the local lemma `L` of `exists_isFitFamily`,
    `FitTwistsExist.lean:41-43`): if `l ^ e l` divides `a` for every prime `l` in `T`, then the
    product of these prime powers divides `a`. -/
theorem stage13_prod_prime_pow_dvd (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) (e : ℕ → ℕ) (a : ℕ)
    (h : ∀ l ∈ T, l ^ e l ∣ a) : ∏ l ∈ T, l ^ e l ∣ a := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hcop : Nat.Coprime (p ^ e p) (∏ l ∈ s, l ^ e l) := by
      apply stage13_coprime_prod
      intro l hl
      have hne : p ≠ l := fun hpl => hp (hpl ▸ hl)
      exact Nat.Coprime.pow _ _
        ((Nat.coprime_primes (hT p (Finset.mem_insert_self p s))
          (hT l (Finset.mem_insert_of_mem hl))).mpr hne)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (h p (Finset.mem_insert_self p s))
      (ih (fun l hl => hT l (Finset.mem_insert_of_mem hl))
        (fun l hl => h l (Finset.mem_insert_of_mem hl)))

/-- Theorem S13-2 (the local lemma `L`, `FitTwistsExist.lean:41-43`, for `a > 0`; upstream uses
    `log⁺ a` and so also covers `a = 0`): for a positive integer `a` and exponents with
    `l ^ e l ∣ a` (for instance `e l = padicValNat l a`), `∑_{l ∈ T} e l * log l ≤ log a` over any
    finite set `T` of primes. -/
theorem stage13_sum_val_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) (e : ℕ → ℕ) (a : ℕ)
    (ha : 0 < a) (h : ∀ l ∈ T, l ^ e l ∣ a) :
    ∑ l ∈ T, (e l : ℝ) * Real.log l ≤ Real.log a := by
  have hle : ∏ l ∈ T, l ^ e l ≤ a := Nat.le_of_dvd ha (stage13_prod_prime_pow_dvd T hT e a h)
  have hle' : ∏ l ∈ T, (l : ℝ) ^ e l ≤ (a : ℝ) := by exact_mod_cast hle
  have hpos : ∀ l ∈ T, (0 : ℝ) < (l : ℝ) ^ e l := fun l hl =>
    pow_pos (by exact_mod_cast (hT l hl).pos) _
  have hlog : Real.log (∏ l ∈ T, (l : ℝ) ^ e l) = ∑ l ∈ T, (e l : ℝ) * Real.log l := by
    rw [Real.log_prod _ _ (fun l hl => (hpos l hl).ne')]
    exact Finset.sum_congr rfl (fun l _ => Real.log_pow _ _)
  rw [← hlog]
  exact Real.log_le_log (Finset.prod_pos hpos) hle'

/-- Theorem S13-3 (several integers at once, in the spirit of the repeated use of `L` at
    `FitTwistsExist.lean:46-48`):
    the total valuation budget of finitely many positive integers `a i` sums to at most
    `∑ log (a i)`. -/
theorem stage13_sum_budget_le {κ : Type*} (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) (I : Finset κ)
    (a : κ → ℕ) (e : κ → ℕ → ℕ) (ha : ∀ i ∈ I, 0 < a i)
    (h : ∀ i ∈ I, ∀ l ∈ T, l ^ e i l ∣ a i) :
    ∑ l ∈ T, (∑ i ∈ I, (e i l : ℝ)) * Real.log l ≤ ∑ i ∈ I, Real.log (a i) := by
  calc ∑ l ∈ T, (∑ i ∈ I, (e i l : ℝ)) * Real.log l
      = ∑ l ∈ T, ∑ i ∈ I, (e i l : ℝ) * Real.log l :=
        Finset.sum_congr rfl (fun l _ => Finset.sum_mul _ _ _)
    _ = ∑ i ∈ I, ∑ l ∈ T, (e i l : ℝ) * Real.log l := Finset.sum_comm
    _ ≤ ∑ i ∈ I, Real.log (a i) :=
        Finset.sum_le_sum (fun i hi => stage13_sum_val_log_le T hT (e i) (a i) (ha i hi) (h i hi))

/-- Theorem S13-4 (the two halves of the row budget, `FitTwistsExist.lean:53`, `add_halves`):
    if the two parts of the local budget each sum to at most `B / 2`, the row budget sums to at
    most `B`. -/
theorem stage13_budget_halves (T : Finset ℕ) (r₁ r₂ w : ℕ → ℝ) {B : ℝ}
    (h1 : ∑ l ∈ T, r₁ l * w l ≤ B / 2) (h2 : ∑ l ∈ T, r₂ l * w l ≤ B / 2) :
    ∑ l ∈ T, (r₁ l + r₂ l) * w l ≤ B := by
  have hsplit : ∑ l ∈ T, (r₁ l + r₂ l) * w l = ∑ l ∈ T, r₁ l * w l + ∑ l ∈ T, r₂ l * w l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => add_mul _ _ _)
  rw [hsplit]
  linarith

/-- Theorem S13-5 (the Selmer length cut-off, `FitTwistsExist.lean:37`): the length
    `⌊x⌋₊.succ` used for the twist strictly exceeds `x = r * rowBudget`. -/
theorem stage13_lt_floor_succ (x : ℝ) : x < ((⌊x⌋₊.succ : ℕ) : ℝ) := by
  rw [Nat.cast_succ]
  exact Nat.lt_floor_add_one x

/-- Theorem S13-6 (auxiliary bookkeeping, no single upstream line; the product `r * rowBudget`
    appears at `FitTwistsExist.lean:37`): if the budgets sum to at most `B` over
    `T`, then `r` times the budgets sum to at most `r * B` for `r ≥ 0`. -/
theorem stage13_scaled_budget (T : Finset ℕ) (β w : ℕ → ℝ) {r B : ℝ} (hr : 0 ≤ r)
    (h : ∑ l ∈ T, β l * w l ≤ B) : ∑ l ∈ T, r * (β l * w l) ≤ r * B := by
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hr

end Stage13Box9FitTwists
