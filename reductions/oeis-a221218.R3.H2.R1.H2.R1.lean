import OMAReductions.R_oeis_a221218_R3_H2_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a221218_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, OMA.S_oeis_a221218.b n (m + p) = OMA.S_oeis_a221218.b n m

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, OMA.S_oeis_a221218.b n (m + p) = OMA.S_oeis_a221218.b n m

theorem main : H1 → H2 → OMA.R_oeis_a221218_R3_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a221218_R3_H2_R1_H2_R1
