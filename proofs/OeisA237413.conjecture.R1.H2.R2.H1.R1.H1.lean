import OMAReductions.R_OeisA237413_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-! Choose one square root of two for each relevant modulus. -/

theorem OMA.solution : OMA.R_OeisA237413_conjecture_R1_H2_R2_H1_R1.H1 := by
  have existsRoot (d : ℕ) :
      ∃ z : ZMod d, d.Prime → (d % 8 = 1 ∨ d % 8 = 7) → z ^ 2 = 2 := by
    by_cases h : d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7)
    · let _ : Fact d.Prime := ⟨h.1⟩
      have h2 : d ≠ 2 := by have := h.2; omega
      obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr h.2
      exact ⟨z, fun _ _ => by rw [sq]; exact hz.symm⟩
    · exact ⟨0, fun hp hc => (h ⟨hp,hc⟩).elim⟩
  exact ⟨fun d => Classical.choose (existsRoot d), fun d => Classical.choose_spec (existsRoot d)⟩
