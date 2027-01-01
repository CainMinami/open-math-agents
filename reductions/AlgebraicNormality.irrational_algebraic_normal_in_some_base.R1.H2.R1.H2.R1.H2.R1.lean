import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 604.
-/

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H2_R1_H2_R1_H2_R1

open Filter NormalNumber
open scoped Topology BigOperators

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 604 → Squarefree d → ∃ b : ℕ, 2 ≤ b ∧ ∀ k : ℕ,
    Tendsto (fun s : ℕ => ((((Finset.range (s^2)) ×ˢ (Finset.range (s^2))).filter
      (fun ij => Nat.sqrt (d * (b ^ (ij.1 + k)) ^ 2) % b ^ k =
        Nat.sqrt (d * (b ^ (ij.2 + k)) ^ 2) % b ^ k)).card : ℝ) / (s : ℝ)^4)
      atTop (𝓝 (1 / (b : ℝ) ^ k))

def H2 : Prop :=
  ∀ d : ℕ, 604 < d → Squarefree d → ∃ b : ℕ, 2 ≤ b ∧ ∀ k : ℕ,
    Tendsto (fun s : ℕ => ((((Finset.range (s^2)) ×ˢ (Finset.range (s^2))).filter
      (fun ij => Nat.sqrt (d * (b ^ (ij.1 + k)) ^ 2) % b ^ k =
        Nat.sqrt (d * (b ^ (ij.2 + k)) ^ 2) % b ^ k)).card : ℝ) / (s : ℝ)^4)
      atTop (𝓝 (1 / (b : ℝ) ^ k))

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 604
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H2_R1_H2_R1_H2_R1
