import OMAReductions.R_mo_257886_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @neoKMS0 and @Dugongue for the definitions, @derek1403 for the reduction
-- and original proof in https://github.com/lefttosolve2/open-math-agents/pull/415130
-- Source: https://mathoverflow.net/questions/257886
-- Use coefficient zero as a witness and bound the index set by a finite initial interval.
open PowerSeries OMA.S_mo_257886

theorem OMA.solution : OMA.R_mo_257886_R1.H2 := by
  intro p hp x hx
  have hE : constantCoeff eisenstein4 = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [eisenstein4]
  have hJ : coeff 0 shiftedJ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp [shiftedJ, hE, constantCoeff_invOfUnit]
  unfold coefficientCount
  refine (Set.ncard_pos (s := {i : ℕ | (i : ℝ) - 1 ≤ x ∧ ¬ (p : ℤ) ∣ coeff i shiftedJ}) ?fin).mpr ?pos
  case pos =>
    refine ⟨0, ⟨by push_cast; linarith, ?_⟩⟩
    rw [hJ]
    exact fun h => hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast h))
  case fin =>
    obtain ⟨N,hN⟩ := exists_nat_gt (x+1)
    refine (Set.finite_Iic N).subset fun i hi => ?_
    have h : (i : ℝ) ≤ N := by linarith [hi.1]
    change i ≤ N
    exact_mod_cast h
