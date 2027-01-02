import OMAReductions.R_Erdos935_erdos_935_parts_i_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 20.
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1_H2_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 10 < r → r ≤ 20 → ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m) ^ r < n ^ (2 * r + 1)

def H2 : Prop :=
  ∀ r : ℕ, 20 < r → ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m) ^ r < n ^ (2 * r + 1)

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 20
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1_H2_R1_H2_R1
