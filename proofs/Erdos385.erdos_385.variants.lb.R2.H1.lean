import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2
import Mathlib


open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos385_erdos_385_variants_lb_R2.H1 := by
  intro hc
  refine ⟨fun n => max (1 - ((Erdos385.F n : ℝ) - n) / √(n : ℝ)) 0, ?_, fun n => ?_⟩
  · refine (isLittleO_one_iff ℝ).2 (tendsto_order.2
      ⟨fun a ha => .of_forall fun n => ha.trans_le (le_max_right _ _), fun ε hε => ?_⟩)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hc (j+1) (by omega)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn h0
    obtain ⟨hF, hsq⟩ := hN n hn
    refine max_lt (lt_of_le_of_lt ?_ hj) hε
    have hF' : (n : ℝ) ≤ Erdos385.F n := by exact_mod_cast hF
    have key : (j : ℝ) * √n ≤ (j+1) * ((Erdos385.F n : ℝ) - n) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by positivity) (sub_nonneg.2 hF')) two_ne_zero,
        mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Nat.cast_sub hF]
      rw [Nat.add_sub_cancel] at hsq
      exact_mod_cast hsq
    rw [sub_le_comm, le_div_iff₀ (by positivity), one_sub_div (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp
    have := (le_div_iff₀ (by positivity : (0:ℝ) < √n)).1
      (sub_le_comm.1 (le_max_left (1 - ((Erdos385.F n : ℝ) - n) / √(n : ℝ)) 0))
    linarith
