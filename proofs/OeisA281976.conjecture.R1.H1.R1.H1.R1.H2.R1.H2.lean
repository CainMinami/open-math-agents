import OMAReductions.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! # Two-square certificates after removing a square and a factor of two -/


private lemma scalePair (m c d : ℕ) (hc : c=1 ∨ c=2)
    (h : ∃ x y : ℕ, m = x^2+y^2) :
    ∀ q ∈ (c*d^2*m).primeFactors, q%4=3 → Even (padicValNat q (c*d^2*m)) := by
  apply Nat.eq_sq_add_sq_iff.mp
  obtain ⟨x,y,rfl⟩ := h
  rcases hc with rfl|rfl
  · exact ⟨d*x,d*y,by ring⟩
  · rcases le_total x y with h|h
    · refine ⟨d*(x+y),d*(y-x),?_⟩
      have he : y-x+x=y := Nat.sub_add_cancel h
      generalize y-x=z at *
      rw [← he]
      ring
    · refine ⟨d*(x+y),d*(x-y),?_⟩
      have he : x-y+y=x := Nat.sub_add_cancel h
      generalize x-y=z at *
      rw [← he]
      ring

theorem OMA.solution : OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H2_R1.H2 := scalePair
