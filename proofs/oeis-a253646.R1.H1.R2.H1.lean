import OMAReductions.R_oeis_a253646_R1_H1_R2
import Mathlib

/-! Repeated division removes an initial segment of the least significant digits. -/

theorem OMA.solution : OMA.R_oeis_a253646_R1_H1_R2.H1 := by
  intro m d hm
  have hq : 0 ∉ Nat.digits 10 (m / 10 ^ d) := by
    induction d with
    | zero => simpa using hm
    | succ d ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases hz : m / 10 ^ d = 0
      · simp [hz]
      rw [Nat.digits_eq_cons_digits_div (by decide) hz] at ih
      exact fun h => ih (List.mem_cons_of_mem _ h)
  refine ⟨hq, ?_⟩
  intro hle hz
  have hpos : 0 < m / 10 ^ d := Nat.div_pos hle (by positivity)
  rw [Nat.digits_eq_cons_digits_div (by decide) hpos.ne', hz] at hq
  exact hq (List.mem_cons.mpr (Or.inl rfl))
