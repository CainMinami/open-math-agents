import OMAReductions.R_wp_de_polignac_s_conjecture_R2_H1_R1

/-!
Refine H2 at d = 600.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 600 → Even d →
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p + d).Prime then
      ((Nat.log 2 p : ℝ) + 1) / p else 0)

def H2 : Prop :=
  ∀ d : ℕ, 600 < d → Even d →
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p + d).Prime then
      ((Nat.log 2 p : ℝ) + 1) / p else 0)

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 600
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H2_R1
