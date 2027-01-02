import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1

/-!
Split H1 at t = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → ∃ B : ℕ, ∀ n u q : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Odd u → padicValNat 2 n = 2 ^ t * u → q.Prime →
    2 ^ (2 ^ t * q) + 1 ∣ 2 ^ padicValNat 2 n + 1 → q ≤ B

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → ∃ B : ℕ, ∀ n u q : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Odd u → padicValNat 2 n = 2 ^ t * u → q.Prime →
    2 ^ (2 ^ t * q) + 1 ∣ 2 ^ padicValNat 2 n + 1 → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 t
  by_cases h : t ≤ 300
  · exact h1 t h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1_H1_R1
