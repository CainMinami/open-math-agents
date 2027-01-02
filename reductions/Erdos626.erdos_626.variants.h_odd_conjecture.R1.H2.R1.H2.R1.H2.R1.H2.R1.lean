import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 20.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 10 < k → k ≤ 20 → ∀ s : ℕ, 2 ≤ s → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ G : SimpleGraph (Fin (t ^ (k * s))), ((2 * k - 1 : ℕ) : ℕ∞) < G.egirth ∧ ((t ^ (s - 1) : ℕ) : ℕ∞) ≤ G.chromaticNumber

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∀ s : ℕ, 2 ≤ s → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ G : SimpleGraph (Fin (t ^ (k * s))), ((2 * k - 1 : ℕ) : ℕ∞) < G.egirth ∧ ((t ^ (s - 1) : ℕ) : ℕ∞) ≤ G.chromaticNumber

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 20
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
