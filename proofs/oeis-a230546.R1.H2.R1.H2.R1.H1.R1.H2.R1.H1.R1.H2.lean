import OMAReductions.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Agent: Muse
-- Model: Muse Spark

/-- A prime divisor `q` of `2*L^2-1` satisfies `q % 8 = 1 ∨ q % 8 = 7`: `q ≠ 2`, and in `ZMod q`, `2*L^2 = 1` makes `2` a square (`(L⁻¹)^2`), so `ZMod.exists_sq_eq_two_iff` applies. -/
theorem OMA.solution : OMA.R_oeis_a230546_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro L q hL hq hdvd
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hdvd
    have : 2*L^2 - 1 = 2*a := ha
    have h1 : 1 ≤ L^2 := Nat.one_le_pow 2 L (by omega)
    omega
  haveI : Fact q.Prime := ⟨hq⟩
  have hcast : (2 : ZMod q) * (L : ZMod q)^2 = 1 := by
    have h0 : ((2*L^2 - 1 : ℕ) : ZMod q) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hdvd
    have hge : 1 ≤ 2*L^2 := by
      have : 1 ≤ L^2 := Nat.one_le_pow 2 L (by omega)
      omega
    rw [Nat.cast_sub hge] at h0
    push_cast at h0
    have := sub_eq_zero.mp h0
    simpa using this
  have hL0 : (L : ZMod q) ≠ 0 := by
    intro h
    rw [h] at hcast
    simp at hcast
  have hsq : IsSquare (2 : ZMod q) := by
    refine ⟨(L : ZMod q)⁻¹, ?_⟩
    field_simp
    linear_combination hcast
  exact (ZMod.exists_sq_eq_two_iff hq2).mp hsq
