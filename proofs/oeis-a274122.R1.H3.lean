import OMAReductions.R_oeis_a274122_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a274122_R1.H3 := by
  intro D step i j hi lt side
  induction j with
  | zero => omega
  | succ j ih =>
    have d := step j (by omega)
    by_cases cross : D j ≠ 0 ∧ D (j+1)=0
    · exact ⟨j,by omega,by omega,cross⟩
    have prev : D i < 0 ∧ 0 ≤ D j ∨ 0 < D i ∧ D j ≤ 0 := by omega
    obtain ⟨k,hk,hj,x⟩ := ih (by
      by_contra! e
      rw [show j=i by omega] at prev
      omega) prev
    exact ⟨k,hk,by omega,x⟩

