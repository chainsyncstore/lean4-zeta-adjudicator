# Stage 5 (Path B — Closing Box #3): Product Formula, Behrend Sets & Class-Group Pigeonhole

> [!IMPORTANT]
> **Black Box Closed:** **Box #3** of our 9-box inventory ([New/Heights/Heights.lean:28-30](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L28-L30) and [New/Data/DataExist.lean:20-45](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L20-L45)).
> **Lean 4.15.0 + Mathlib Module:** [Stage5Box3Elementary.lean](../../lean/Stage5Box3Elementary.lean) (`6` theorems, zero `sorry`, zero custom axioms, verified via Lean 4.15.0 (`lake env lean`)).
> **Remaining Black-Box Count:** **8** (`2` Tier-1 analytic boxes + `6` automorphic/arithmetic boxes).

---

## 1. What Box #3 Closes (100% From Scratch in Lean 4.15.0)

| Theorem in `Stage5Box3Elementary.lean` | Upstream Target (`grh-compact/src/`) | Mathematical Content |
|---|---|---|
| `stage5_nat_log_eq_sum_prime_val` (**B3-1**) | [Heights.lean:28-30](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L28-L30) | Strong-induction Fundamental Theorem of Arithmetic in logs: $\log n = \sum_{p < M} v_p(n)\log p$ |
| `stage5_rat_log_product_formula` (**B3-2**) | [Heights.lean:28-30](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L28-L30) | Concrete $\mathbb{Q}$ product formula: $\log |q| + \sum_{p < M} \log |q|_p = 0$ for all $q \in \mathbb{Q}^\times$ |
| `stage5_behrend_exists_large_sphere` (**B3-3**) | [DataExist.lean:23](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L23) | Fiberwise pigeonhole on $\{0, \dots, M-1\}^n$: some sphere of squared radius $k < nM^2$ has size $\ge M^n / (nM^2)$ |
| `stage5_behrend_sphere_no_linear_relation` (**B3-4**) | [DataExist.lean:29-36](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L29-L36) | Strict convexity on a Behrend sphere: $(i+a)v = iw + au$ ($i, a > 0$) forces $u = v$ |
| `stage5_behrend_base_expansion_inj` (**B3-5**) | [DataExist.lean:24-28](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L24-L28) | Base-$B$ expansion injectivity on $\{0, \dots, M-1\}^n$ for $M \le B$ |
| `stage5_class_group_pigeonhole` (**B3-6**) | [DataExist.lean:41-45](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L41-L45) | Pigeonhole in any finite commutative group $G$: among $|G|+1$ inverse pairs $(I_i, J_i)$, some $i \neq j$ has $I_i J_j = 1$ |

---

## 2. Honest Note on Remaining Pieces of `DataExist.lean`

Within `DataExist.lean`, the three core Behrend ingredients of `exists_three_term_free` (sphere pigeonhole, strict convexity, base-$B$ injectivity), `exists_mul_principal` (class-group pigeonhole), and `Heights.lean`'s concrete `log_product_formula` (for $q \in \mathbb{Q}^\times$) are now **100% kernel-checked in Lean 4.15.0**. The only remaining analytic input inside `exists_data` (`DataExist.lean:56`) is `exists_prime_modEq_one_log_mem` (weak Siegel–Walfisz from `AuxiliaryPrimes.lean`), which belongs to **Box #2** (`AuxiliaryPrimes` + `ZeroFreeTwist` + `PolyaVinogradov`).
