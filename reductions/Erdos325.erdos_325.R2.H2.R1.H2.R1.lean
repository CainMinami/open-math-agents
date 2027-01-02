import OMAReductions.R_Erdos325_erdos_325_R2_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos325_erdos_325_R2_H2_R1_H2_R1

open Asymptotics Filter

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ 3 ≤ C ^ k * Erdos325.cardIsSumThreePowerBelow k x ^ k

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ 3 ≤ C ^ k * Erdos325.cardIsSumThreePowerBelow k x ^ k

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos325_erdos_325_R2_H2_R1_H2_R1
