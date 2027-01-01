import OMAReductions.R_Erdos626_erdos_626_parts_ii_R1_H2_R1

/-!
Refine H2 at m = 606.
-/

namespace OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1_H2_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ m : ℕ, 303 < m → m ≤ 606 → ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth →
      ∃ f : Fin n → Fin ⌊(n : ℝ) ^ (L + ε)⌋₊, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < (n : ℝ) ^ (L - ε) →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)

def H2 : Prop :=
  ∀ m : ℕ, 606 < m → ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth →
      ∃ f : Fin n → Fin ⌊(n : ℝ) ^ (L + ε)⌋₊, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < (n : ℝ) ^ (L - ε) →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 606
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1_H2_R1
