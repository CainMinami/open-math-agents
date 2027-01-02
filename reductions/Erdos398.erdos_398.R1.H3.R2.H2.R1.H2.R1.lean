import OMAReductions.R_Erdos398_erdos_398_R1_H3_R2_H2_R1

/-!
Refine H2 at n = 800.
-/

namespace OMA.R_Erdos398_erdos_398_R1_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 800 → ∃ p k : ℕ, p.Prime ∧ n + k + 1 = p ∧ k ≤ n ∧ ¬ IsSquare ((k.factorial : ZMod p) * (k.factorial - (-1 : ZMod p) ^ k))

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → ∃ p k : ℕ, p.Prime ∧ n + k + 1 = p ∧ k ≤ n ∧ ¬ IsSquare ((k.factorial : ZMod p) * (k.factorial - (-1 : ZMod p) ^ k))

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 800
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos398_erdos_398_R1_H3_R2_H2_R1_H2_R1
