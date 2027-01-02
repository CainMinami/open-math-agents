import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Odd n → 1000 ≤ n →
    ∃ k l m : ℕ, Squarefree k ∧ n = k + 2 ^ l + 2 ^ m

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Odd n → 1000 ≤ n →
    ∃ k l m : ℕ, Squarefree k ∧ n = k + 2 ^ l + 2 ^ m

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1_H2_R1
