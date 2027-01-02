import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1

/-!
Split H2 at n = 427.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 127 ≤ n → n ≤ 427 → Squarefree n → (n % 8 = 5 ∨ n % 8 = 7) →
    CongruentNumber.congruentNumber n

def H2 : Prop :=
  ∀ n : ℕ, 427 < n → Squarefree n → (n % 8 = 5 ∨ n % 8 = 7) →
    CongruentNumber.congruentNumber n

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 427
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1_H2_R1
