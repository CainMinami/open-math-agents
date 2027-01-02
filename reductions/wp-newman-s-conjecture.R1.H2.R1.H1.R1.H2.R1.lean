import OMAReductions.R_wp_newman_s_conjecture_R1_H2_R1_H1_R1

/-!
Refine H2 at M = 602.
-/

namespace OMA.R_wp_newman_s_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 301 < M → M ≤ 602 → Even M → ¬ IsPrimePow M →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

def H2 : Prop :=
  ∀ M : ℕ, 602 < M → Even M → ¬ IsPrimePow M →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 602
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_wp_newman_s_conjecture_R1_H2_R1_H1_R1_H2_R1
