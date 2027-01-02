import OMAReductions.R_oeis_a262785_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a262785_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Even n →
    n ∉ ({2, 34, 72, 538} : Finset ℕ) →
    ∃ t1 t2 : ℕ × ℕ × ℕ × ℤ, t1 ≠ t2 ∧
      OMA.S_oeis_a262785.P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 ∧
      OMA.S_oeis_a262785.P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Even n →
    n ∉ ({2, 34, 72, 538} : Finset ℕ) →
    ∃ t1 t2 : ℕ × ℕ × ℕ × ℤ, t1 ≠ t2 ∧
      OMA.S_oeis_a262785.P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 ∧
      OMA.S_oeis_a262785.P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2

theorem main : H1 → H2 → OMA.R_oeis_a262785_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a262785_R1_H1_R1_H2_R1
