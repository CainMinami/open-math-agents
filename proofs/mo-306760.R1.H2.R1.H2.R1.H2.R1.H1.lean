import OMAReductions.R_mo_306760_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The odd multiples of three in the interval are 303 + 6i for i < 50. -/

open OMA.S_mo_306760

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem checkRange : ∀ i : Fin 50,
    3 * nonunitaryDivisorSum (303 + 6 * i.val) ≠ 2 * (303 + 6 * i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_306760_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hodd hthree _
  obtain ⟨a, ha⟩ := hodd
  let i : Fin 50 := ⟨(m - 303) / 6, by omega⟩
  have e : 303 + 6 * i.val = m := by dsimp [i]; omega
  have h := checkRange i
  rw [e] at h
  exact h
