import OMAReductions.R_oeis_a390549_R1_H1_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a390549_R1_H1_R1_H1_R1.H2 := by
  intro f D hd blocks
  let w := fun m : ℕ => D * (1 / (m:ℝ)^2) + 2 * ((m:ℝ)^4 * (1/2:ℝ)^m)
  have hw : Summable w :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left D).add
      ((summable_pow_mul_geometric_of_norm_lt_one 4
        (show ‖(1/2:ℝ)‖ < 1 by norm_num)).mul_left 2)
  refine ⟨∑' i, w i,fun k hk => ?_⟩
  have e : Icc 2 (2^k-1) = Ico 2 (2^k) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [e]
  clear e
  apply le_trans _ (hw.sum_le_tsum (Ico 1 k) (by intros; unfold w; positivity))
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have le : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    rw [pow_succ', ← sum_Ico_consecutive _ le (show 2^k ≤ 2*2^k by omega), sum_Ico_succ_top hk]
    exact add_le_add ih (blocks k hk)
