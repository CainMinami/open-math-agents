import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R2.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R2
-- Credit: @Zauberio

/-!
# Exact 2-Fold XOR Product Counting Identity (`R4.H1.R1.H2.R4.H1.R2.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R2.H3`:
1. `BitstringEncoding.undelimit (BitstringEncoding.delimit u ++ v) = some (u, v)`, so `unpair`
   recovers `(f x₁, f x₂)` exactly.
2. Letting `A = {x : Fin n → Bool | pred(n, f x, r) = B x}` and `p = A.card / 2^n`, the pairs
   `(x₁, x₂)` where `pred(x₁) ^^ pred(x₂) = B(x₁) ^^ B(x₂)` form the disjoint union
   `(A ×ˢ A) ∪ (Aᶜ ×ˢ Aᶜ)`, giving cardinality `A.card^2 + (2^n - A.card)^2` and rate
   `p^2 + (1 - p)^2 = 1/2 + 2 * (p - 1/2)^2`.
-/

namespace OMA.Proof_R4_H1_R1_H2_R4_H1_R2_H3

open Finset ComplexityTheory

private lemma xor_eq_iff (a1 a2 b1 b2 : Bool) :
    ((a1 ^^ a2) = (b1 ^^ b2)) ↔ ((a1 = b1 ∧ a2 = b2) ∨ (a1 ≠ b1 ∧ a2 ≠ b2)) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R2.H3 := by
  intro f B pred n r
  dsimp only
  simp only [BitstringEncoding.undelimit_delimit]
  let A : Finset (Fin n → Bool) :=
    univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = B (List.ofFn x)
  have hfilt :
      (univ.filter fun q : (Fin n → Bool) × (Fin n → Bool) =>
        (pred (n, f (List.ofFn q.1), r) ^^ pred (n, f (List.ofFn q.2), r)) =
        (B (List.ofFn q.1) ^^ B (List.ofFn q.2))) =
      (A ×ˢ A) ∪ (Aᶜ ×ˢ Aᶜ) := by
    ext ⟨x1, x2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_compl, A]
    exact xor_eq_iff _ _ _ _
  rw [hfilt]
  have hdisj : Disjoint (A ×ˢ A) (Aᶜ ×ˢ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro ⟨x1, x2⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  have hcard_compl : Aᶜ.card = 2 ^ n - A.card := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : A.card ≤ 2 ^ n := by
    calc A.card ≤ (univ : Finset (Fin n → Bool)).card := Finset.card_le_univ A
      _ = 2 ^ n := by simp
  rw [hcard_compl]
  have hsubQ : ((2 ^ n - A.card : ℕ) : ℚ) = (2 : ℚ) ^ n - (A.card : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  push_cast
  rw [hsubQ]
  have h2pow : (2 : ℚ) ^ (2 * n) = ((2 : ℚ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have hpow_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [h2pow]
  field_simp [hpow_ne]
  ring

end OMA.Proof_R4_H1_R1_H2_R4_H1_R2_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R2.H3 :=
  OMA.Proof_R4_H1_R1_H2_R4_H1_R2_H3.h3_main
