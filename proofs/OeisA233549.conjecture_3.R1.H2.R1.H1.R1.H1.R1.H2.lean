import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Orient the two roots of minus one and cancel the nonzero multiplier. -/

theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  have ex (q : ℕ) : ∃ z : ZMod q, z^2 = -1 ∨ ¬(q.Prime ∧ q%4 = 1) := by
    by_cases h : q.Prime ∧ q%4 = 1
    · let : Fact q.Prime := ⟨h.1⟩
      obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).mpr (by omega)
      exact ⟨z,Or.inl (by rw [sq]; exact hz.symm)⟩
    · exact ⟨0,Or.inr h⟩
  choose r hr using ex
  refine ⟨r, ?_⟩
  intro q hp h4
  let : Fact q.Prime := ⟨hp⟩
  have hsqr := (hr q).resolve_right (not_not.mpr ⟨hp,h4⟩)
  refine ⟨hsqr, ?_⟩
  intro u v hd
  have hs : ((u : ZMod q) * v)^2 = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hv : (v : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hs
  refine ⟨fun h => hv ((ZMod.natCast_eq_zero_iff _ _).mpr h), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hsqr.symm) with h|h
  · left
    rw [← h, mul_inv_cancel_right₀ hv]
  · right
    rw [← neg_mul, ← h, mul_inv_cancel_right₀ hv]
