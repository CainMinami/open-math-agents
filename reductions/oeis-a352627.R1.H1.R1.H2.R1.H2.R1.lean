import OMAReductions.R_oeis_a352627_R1_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a352627_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 4 = 1 → 2000 < n →
    ∃ c d s t : ℕ,
      s ^ 2 * t + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 1 → 2000 < n →
    ∃ c d s t : ℕ,
      s ^ 2 * t + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352627_R1_H1_R1_H2_R1_H2_R1
