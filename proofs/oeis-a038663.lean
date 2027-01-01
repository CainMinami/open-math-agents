import OMAStatements.S_oeis_a038663
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

-- Source: https://oeis.org/A038663 (Václav Kotesovec, 2021)
-- Credit: @KoaOkano (original solution, PR #10296)
-- Shorter proof: @dronhond. Use a uniform ratio estimate in the original
-- dominated-convergence argument, avoiding a separate polynomial bound.

open OMA.S_oeis_a038663 Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a038663.main := by
  let r (k : ℕ) := 1 / (Nat.fib (k+2) : ℝ)
  have pos (k : ℕ) : 0 < (Nat.fib (k+2) : ℝ) :=
    by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < k+2)
  have hp (k) : 0 < r k := one_div_pos.mpr (pos k)
  have s : Summable r := by
    refine summable_of_ratio_norm_eventually_le (show (2:ℝ)/3 < 1 by norm_num)
      (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (hp _).le, Real.norm_of_nonneg (hp _).le]
    unfold r
    rw [← mul_div_assoc, div_le_div_iff₀ (pos _) (pos _)]
    have h : 3 * Nat.fib (k+2) ≤ 2 * Nat.fib (k+3) := by
      rw [show Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) from Nat.fib_add_two,
        Nat.fib_add_two (n := k)]
      have := Nat.fib_le_fib_succ (n := k)
      omega
    linarith [show 3 * (Nat.fib (k+2):ℝ) ≤ 2 * (Nat.fib (k+3):ℝ) by exact_mod_cast h]
  have hs : Summable (fun k : ℕ => 1 / (Nat.fib (k+1):ℝ)) :=
    (summable_nat_add_iff 1).mp s
  have c : reciprocalConstant - 1 = ∑' k, r k := by
    unfold reciprocalConstant
    rw [hs.tsum_eq_zero_add]
    simp [r, Nat.add_assoc]
  have t := tendsto_tsum_of_dominated_convergence
    (f := fun n k : ℕ => ((n / Nat.fib (k+2) : ℕ) : ℝ) / n) (g := r) s
    (fun k => by
      simpa [Function.comp_def, r, one_div, inv_mul_eq_div, Nat.floor_div_natCast] using
        (tendsto_nat_floor_mul_div_atTop (hp k).le).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      intro k
      rw [Real.norm_of_nonneg (by positivity)]
      unfold r
      rw [div_le_div_iff₀ (by positivity) (pos _), one_mul]
      exact_mod_cast Nat.div_mul_le_self n (Nat.fib (k+2)))
  have u := t.div_const (∑' k, r k)
  rw [div_self (s.tsum_pos (fun k => (hp k).le) 0 (hp 0)).ne'] at u
  simpa only [c, tsum_div_const, value, div_div, mul_comm] using u
