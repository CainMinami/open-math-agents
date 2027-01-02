import OMAReductions.R_oeis_a307812_R1_H1_R1

/-!
Refine H2 at t = 600.
-/

namespace OMA.R_oeis_a307812_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 300 < t → t ≤ 600 → (∃ n : ℕ, 0 < n ∧ t = n * (n + 1) / 2 ∧ 0 ∉ Nat.digits 10 t ∧
      (Nat.digits 10 t).prod = n) → t = 1 ∨ t = 15

def H2 : Prop :=
  ∀ t : ℕ, 600 < t → (∃ n : ℕ, 0 < n ∧ t = n * (n + 1) / 2 ∧ 0 ∉ Nat.digits 10 t ∧
      (Nat.digits 10 t).prod = n) → t = 1 ∨ t = 15

theorem main : H1 → H2 → OMA.R_oeis_a307812_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 600
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a307812_R1_H1_R1_H2_R1
