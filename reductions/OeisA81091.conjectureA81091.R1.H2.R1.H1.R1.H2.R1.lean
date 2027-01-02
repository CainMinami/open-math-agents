import OMAReductions.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1

/-!
Refine H2 at N = 600.
-/

namespace OMA.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 300 < N → N ≤ 600 → ∃ n : ℕ, N ≤ n ∧ ∃ s : Finset ℕ, n.sqrt < s.card ∧
    ∀ p ∈ s, 2 ^ n ≤ p ∧ p < 2 ^ (2 * n) ∧ p.bits.count true = 3 ∧
      ∀ q : ℕ, q.Prime → q ∣ p → p < 4 * q ^ 2

def H2 : Prop :=
  ∀ N : ℕ, 600 < N → ∃ n : ℕ, N ≤ n ∧ ∃ s : Finset ℕ, n.sqrt < s.card ∧
    ∀ p ∈ s, 2 ^ n ≤ p ∧ p < 2 ^ (2 * n) ∧ p.bits.count true = 3 ∧
      ∀ q : ℕ, q.Prime → q ∣ p → p < 4 * q ^ 2

theorem main : H1 → H2 → OMA.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 600
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1_H2_R1
