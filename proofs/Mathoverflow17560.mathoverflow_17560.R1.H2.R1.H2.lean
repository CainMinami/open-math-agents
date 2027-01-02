import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib
-- Step Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H2
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H2 := by
  intro x hx
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(LinearIndependent.pair_iff' one_ne_zero).2 fun a h => hx ⟨a, ?_⟩,
    (LinearIndependent.pair_iff' (Complex.ofReal_ne_zero.2 l2.ne')).2 fun a h => ?_⟩
  · rw [Rat.smul_def, mul_one] at h
    exact_mod_cast h
  rw [Rat.smul_def] at h
  replace h : (a:ℝ) * Real.log 2 = Real.log 3 := by exact_mod_cast h
  have a0 : 0 < a := by
    have : (0:ℝ) < a := pos_of_mul_pos_left (h ▸ l3) l2.le
    exact_mod_cast this
  have n0 := Rat.num_pos.2 a0
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le n0.le
  have e : (3:ℝ) ^ a.den = 2 ^ m := by
    apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    rw [Real.log_pow, Real.log_pow, ← h, Rat.cast_def, hm, Int.cast_natCast]
    field_simp
  have e' : 3 ^ a.den = 2 ^ m := by exact_mod_cast e
  have o : Odd (3 ^ a.den) := Odd.pow (by decide)
  rw [e', Nat.odd_pow_iff (by omega)] at o
  exact absurd o (by decide)
