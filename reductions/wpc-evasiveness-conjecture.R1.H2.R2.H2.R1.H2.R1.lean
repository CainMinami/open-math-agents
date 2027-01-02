import OMAReductions.R_wpc_evasiveness_conjecture_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 642.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R2_H2_R1_H2_R1

open OMA.S_wpc_evasiveness_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 321 < n → n ≤ 642 → Odd n → ¬ IsPrimePow n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

def H2 : Prop :=
  ∀ n : ℕ, 642 < n → Odd n → ¬ IsPrimePow n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 642
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R2_H2_R1_H2_R1
