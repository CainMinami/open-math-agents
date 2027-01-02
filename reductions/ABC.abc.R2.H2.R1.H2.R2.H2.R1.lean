import OMAReductions.R_ABC_abc_R2_H2_R1_H2_R2

/-!
Split H2 at k = 301.
-/

namespace OMA.R_ABC_abc_R2_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
    ((ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v : ℕ) : ℝ) ^
      (1 + (1 : ℝ) / (k : ℝ)) < (v : ℝ) ^ 16 → v ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
    ((ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v : ℕ) : ℝ) ^
      (1 + (1 : ℝ) / (k : ℝ)) < (v : ℝ) ^ 16 → v ≤ M

theorem main : H1 → H2 → OMA.R_ABC_abc_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 301
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_ABC_abc_R2_H2_R1_H2_R2_H2_R1
