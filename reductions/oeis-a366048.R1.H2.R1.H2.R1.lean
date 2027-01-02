import OMAReductions.R_oeis_a366048_R1_H2_R1

/-!
Refine H2 at n = 700.
-/

namespace OMA.R_oeis_a366048_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 700 → ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ,
    ∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.divisors (k + i)).card = C

def H2 : Prop :=
  ∀ n : ℕ, 700 < n → ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ,
    ∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.divisors (k + i)).card = C

theorem main : H1 → H2 → OMA.R_oeis_a366048_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 700
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a366048_R1_H2_R1_H2_R1
