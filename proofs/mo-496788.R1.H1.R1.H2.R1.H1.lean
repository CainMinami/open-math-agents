import OMAReductions.R_mo_496788_R1_H1_R1_H2_R1
import Mathlib

-- One witness covers every even bound in this window: r = 61 and p = 1321.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_mo_496788_R1_H1_R1_H2_R1.H1 := by
  intro B _ hB _
  have hm : Nat.Prime (2 ^ 61 - 1) :=
    lucas_lehmer_sufficiency 61 (by decide) (by norm_num)
  refine ⟨61, 1321, by decide, by omega, by norm_num, by decide, ?_⟩
  rw [Nat.totient_prime hm]
  decide
