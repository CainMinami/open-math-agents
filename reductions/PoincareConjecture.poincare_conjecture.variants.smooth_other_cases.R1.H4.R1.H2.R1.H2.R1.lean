import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1_H2_R1

open PoincareConjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n > 200 → n % 2 = 0 → n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
    96 ≤ n % 192 → ¬ SmoothConjectureFor.{0} n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n > 200 → n % 2 = 0 → n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
    96 ≤ n % 192 → ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1_H2_R1
