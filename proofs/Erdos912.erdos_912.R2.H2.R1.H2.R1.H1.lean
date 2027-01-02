import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1.H1 := by
  intro h M hM
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK2, hK⟩ := h M hM (m+1) (by omega)
  refine ⟨K, fun n hn => ?_⟩
  have pos (n : ℕ) (hn : K ≤ n) : 0 < Real.sqrt ((n : ℝ) / Real.log n) := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos this))
  have a := pos n hn
  have b := pos K le_rfl
  rw [Real.dist_eq, abs_sub_comm, div_sub_div _ _ b.ne' a.ne', abs_div, abs_of_pos (mul_pos b a)]
  refine lt_of_le_of_lt ?_ hm
  rw [div_le_div_iff₀ (mul_pos b a) (by positivity), one_mul, mul_comm]
  have := hK K n le_rfl hn
  push_cast at this
  simpa only [mul_comm (Real.sqrt _) (Nat.cast _)] using this
