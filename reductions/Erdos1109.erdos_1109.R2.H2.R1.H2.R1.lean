import OMAReductions.R_Erdos1109_erdos_1109_R2_H2_R1

/-!
Refine H2 at k = 20.
-/

namespace OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H2_R1

open Filter Asymptotics
open scoped Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 10 < k → k ≤ 20 → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 20
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H2_R1
