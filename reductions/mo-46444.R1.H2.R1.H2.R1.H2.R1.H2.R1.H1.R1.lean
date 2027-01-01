import OMAReductions.R_mo_46444_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (602, 1204] at n = 903.
-/

namespace OMA.R_mo_46444_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_46444

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 903 → (∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ∃ x y : G, x*y ≠ y*x) →
    ¬ HasGnu n n

def H2 : Prop :=
  ∀ n : ℕ, 903 < n → n ≤ 1204 → (∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ∃ x y : G, x*y ≠ y*x) →
    ¬ HasGnu n n

theorem main : H1 → H2 → OMA.R_mo_46444_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 903
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_46444_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
