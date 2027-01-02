import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R1.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R1
-- Credit: @Zauberio

/-!
# Exact Ideal Acceptance Identity and Advantage Transfer (`R4.H1.R1.H2.R4.H1.R1.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R1.H3`:
for the prediction-checking distinguisher `D(n, y, b :: r) = decide (pred(n, y, r) = b)`:
1. On `(f(x), B(x))`, `D` accepts iff `pred(n, f(x), r) = B(x)`.
2. On `(f(x), false)` and `(f(x), true)`, the two acceptance sets partition `Fin n → Bool`,
   so their cardinalities sum to `2^n` and the ideal acceptance rate is identically `1/2`.
-/

namespace OMA.Proof_R4_H1_R1_H2_R4_H1_R1_H3

open Finset

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R1.H3 := by
  intro f B pred n r
  dsimp only
  have hreal :
      (univ.filter fun x : Fin n → Bool =>
        decide (pred (n, f (List.ofFn x), (B (List.ofFn x) :: r).drop 1) =
          (B (List.ofFn x) :: r).headD false) = true) =
      (univ.filter fun x : Fin n → Bool =>
        pred (n, f (List.ofFn x), r) = B (List.ofFn x)) := by
    ext x
    simp
  have hfalse :
      (univ.filter fun x : Fin n → Bool =>
        decide (pred (n, f (List.ofFn x), (false :: r).drop 1) =
          (false :: r).headD false) = true) =
      (univ.filter fun x : Fin n → Bool =>
        pred (n, f (List.ofFn x), r) = false) := by
    ext x
    simp
  have htrue :
      (univ.filter fun x : Fin n → Bool =>
        decide (pred (n, f (List.ofFn x), (true :: r).drop 1) =
          (true :: r).headD false) = true) =
      (univ.filter fun x : Fin n → Bool =>
        pred (n, f (List.ofFn x), r) = true) := by
    ext x
    simp
  rw [hreal, hfalse, htrue]
  have hpart :
      (univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = false).card +
      (univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = true).card = 2 ^ n := by
    have hdisj : Disjoint
        (univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = false)
        (univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = true) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [h1] at h2
      cases h2
    have hunion :
        (univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = false) ∪
        (univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = true) = univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases pred (n, f (List.ofFn x), r) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  have hpartQ :
      ((univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = false).card : ℚ) +
      ((univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = true).card : ℚ) =
      (2 : ℚ) ^ n := by
    exact_mod_cast hpart
  have hpow : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hpartQ]
  field_simp [hpow]

end OMA.Proof_R4_H1_R1_H2_R4_H1_R1_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R1.H3 :=
  OMA.Proof_R4_H1_R1_H2_R4_H1_R1_H3.h3_main
