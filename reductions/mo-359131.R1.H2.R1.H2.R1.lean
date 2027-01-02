import OMAReductions.R_mo_359131_R1_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_mo_359131_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ S.sum id = n ∧ ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ k

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ S.sum id = n ∧ ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ k

theorem main : H1 → H2 → OMA.R_mo_359131_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_359131_R1_H2_R1_H2_R1
