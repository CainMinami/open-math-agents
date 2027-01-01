import OMAReductions.R_oeis_a318487_R1_H2_R1

/-!
Refine H2 at n = 400508.
-/

namespace OMA.R_oeis_a318487_R1_H2_R1_H2_R1

open OMA.S_oeis_a318487

def H1 : Prop :=
  ∀ n : ℕ, 200254 < n → n ≤ 400508 → Even n →
    ∃ x y : ℕ, IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n

def H2 : Prop :=
  ∀ n : ℕ, 400508 < n → Even n →
    ∃ x y : ℕ, IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n

theorem main : H1 → H2 → OMA.R_oeis_a318487_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 400508
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a318487_R1_H2_R1_H2_R1
