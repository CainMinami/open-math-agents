import OMAReductions.R_Green60_green_60_R2_H2_R1

-- Reduction Green60.green_60.R2.H2.R1.H2.R1 of step Green60.green_60.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green60_green_60_R2_H2_R1_H2_R1

open Finset
open scoped Pointwise
open OMA.R_Green60_green_60_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ a b c d : ℕ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ S : Finset ℕ, (∀ s ∈ S, (∃ x, s = a + x^2) ∧ (∃ x, s = b + x^2) ∧
      (∃ x, s = c + x^2) ∧ (∃ x, s = d + x^2)) → S.card ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ a b c d : ℕ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ S : Finset ℕ, (∀ s ∈ S, (∃ x, s = a + x^2) ∧ (∃ x, s = b + x^2) ∧
      (∃ x, s = c + x^2) ∧ (∃ x, s = d + x^2)) → S.card ≤ C

theorem main : H1 → H2 →
    OMA.R_Green60_green_60_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Green60_green_60_R2_H2_R1_H2_R1
