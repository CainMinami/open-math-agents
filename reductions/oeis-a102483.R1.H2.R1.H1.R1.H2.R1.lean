import OMAReductions.R_oeis_a102483_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 1000002000.
-/

namespace OMA.R_oeis_a102483_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 500001000 < n → n ≤ 1000002000 → ∀ w : List ℕ, (∀ d ∈ w, d ≤ 1) →
    (4 ^ (n + 1) - 1) / 3 ≠ 3 ^ w.length + 2 * Nat.ofDigits 3 w

def H2 : Prop :=
  ∀ n : ℕ, 1000002000 < n → ∀ w : List ℕ, (∀ d ∈ w, d ≤ 1) →
    (4 ^ (n + 1) - 1) / 3 ≠ 3 ^ w.length + 2 * Nat.ofDigits 3 w

theorem main : H1 → H2 → OMA.R_oeis_a102483_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1000002000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a102483_R1_H2_R1_H1_R1_H2_R1
