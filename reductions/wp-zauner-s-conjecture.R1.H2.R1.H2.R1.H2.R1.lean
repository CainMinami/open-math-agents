import OMAReductions.R_wp_zauner_s_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 40.
-/

namespace OMA.R_wp_zauner_s_conjecture_R1_H2_R1_H2_R1_H2_R1

open Complex OMA.S_wp_zauner_s_conjecture

def H1 : Prop :=
  ∀ d : ℕ, 20 < d → d ≤ 40 → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧ ∀ c : ZMod d × ZMod d, c ≠ (0, 0) → ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)

def H2 : Prop :=
  ∀ d : ℕ, 40 < d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧ ∀ c : ZMod d × ZMod d, c ≠ (0, 0) → ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_wp_zauner_s_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 40
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_zauner_s_conjecture_R1_H2_R1_H2_R1_H2_R1
