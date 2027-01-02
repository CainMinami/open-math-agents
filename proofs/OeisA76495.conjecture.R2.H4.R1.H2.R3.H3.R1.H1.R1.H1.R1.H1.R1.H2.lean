import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Uniform gap in the exponent for the modulus 44 branch: a+1 = 10t with t = 1 or
t ≥ 733 forces a = 9 or a ≥ 7329, so no exponent lies in (75, 150]. -/

namespace A76495Gap

lemma cofactor_gap (a t : ℕ) (he : a+1 = 10*t)
    (ht : t = 1 ∨ (t.Prime ∧ t%44 = 29 ∧ 733 ≤ t)) :
    a = 9 ∨ 7329 ≤ a := by
  rcases ht with h | ⟨_, _, h⟩ <;> omega

lemma impossible (a t : ℕ) (hl : 75 < a) (hu : a ≤ 150)
    (he : a+1 = 10*t) (ht : t = 1 ∨ (t.Prime ∧ t%44 = 29 ∧ 733 ≤ t)) : False := by
  have := cofactor_gap a t he ht
  omega

end A76495Gap

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro a t s hl hu he ht _
  exact (A76495Gap.impossible a t hl hu he ht).elim
