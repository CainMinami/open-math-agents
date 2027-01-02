import OMAReductions.R_oeis_a015827_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a015827.R1.H2.R1.H2.R1 at N = 999930;
witness q = 999931 and p = 2 * q - 3 = 1999859, both prime. -/

namespace OMA.R_oeis_a015827_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ N : ℕ, 99970 < N → N ≤ 999930 → ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧ (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

def H2 : Prop := ∀ N : ℕ, 999930 < N → ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧ (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

theorem H1_holds : H1 := by
  intro N _ hN
  exact ⟨1999859, 999931, by omega, by omega, by norm_num, by norm_num, Or.inr (Or.inl rfl)⟩

theorem main : H1 → H2 → OMA.R_oeis_a015827_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  rcases Nat.lt_or_ge 999930 N with h | h
  · exact h2 N h
  · exact h1 N hlo h

end OMA.R_oeis_a015827_R1_H2_R1_H2_R1_H2_R1
