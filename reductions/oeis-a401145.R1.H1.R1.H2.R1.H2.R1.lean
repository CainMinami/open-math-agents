import OMAReductions.R_oeis_a401145_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_oeis_a401145_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a401145

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → Odd n → n % 4 = 3 →
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → Odd n → n % 4 = 3 →
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a401145_R1_H1_R1_H2_R1_H2_R1
