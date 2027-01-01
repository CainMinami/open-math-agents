import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1

/-!
Refine H2 at j = 602.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, 301 < j → j ≤ 602 → ∃ N : ℕ, ∀ n ≥ N, ∃ p k b : ℕ,
    n < p ∧ 0 < k ∧ 0 < b ∧ (n*k*b+1)^j ≤ n^(j+1) ∧
    ∀ (D : Finset (Fin n)) (A : Finset ℕ), (∀ z ∈ A, z < p) →
      (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → (a+t*(i.val+1))%p ∈ A) →
      D.card ≤ b*A.card

def H2 : Prop :=
  ∀ j : ℕ, 602 < j → ∃ N : ℕ, ∀ n ≥ N, ∃ p k b : ℕ,
    n < p ∧ 0 < k ∧ 0 < b ∧ (n*k*b+1)^j ≤ n^(j+1) ∧
    ∀ (D : Finset (Fin n)) (A : Finset ℕ), (∀ z ∈ A, z < p) →
      (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → (a+t*(i.val+1))%p ∈ A) →
      D.card ≤ b*A.card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 602
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1_H2_R1
