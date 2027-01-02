import OMAReductions.R_oeis_a284641_R1_H3_R1

/-!
Refine H2 at n = 28491824380154.
-/

namespace OMA.R_oeis_a284641_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 14245912190077 < n → n ≤ 28491824380154 → ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

def H2 : Prop :=
  ∀ n : ℕ, 28491824380154 < n → ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

theorem main : H1 → H2 → OMA.R_oeis_a284641_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 28491824380154
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a284641_R1_H3_R1_H2_R1
