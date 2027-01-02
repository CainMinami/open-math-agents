import OMAReductions.R_OeisA2_density_one_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 40.
-/

namespace OMA.R_OeisA2_density_one_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 20 < k → k ≤ 40 → ∃ B : ℕ, ∀ b : ℕ, B ≤ b → 2 * k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card ≤ (k + 2) * b

def H2 : Prop :=
  ∀ k : ℕ, 40 < k → ∃ B : ℕ, ∀ b : ℕ, B ≤ b → 2 * k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card ≤ (k + 2) * b

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 40
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA2_density_one_R1_H1_R1_H2_R1_H2_R1
