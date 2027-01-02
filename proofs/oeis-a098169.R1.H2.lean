import OMAReductions.R_oeis_a098169_R1
import Mathlib
open Filter Real

theorem OMA.solution : OMA.R_oeis_a098169_R1.H2 := by
  intro M hM
  let p := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  have ht : Tendsto (fun i : ℕ => (p i:ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 ?_)
    intro n
    filter_upwards [eventually_ge_atTop n] with i hi
    have := Nat.add_two_le_nth_prime (i-1)
    change n ≤ Nat.nth Nat.Prime (i-1)
    omega
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)),
    ht.eventually (eventually_ge_atTop 32),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop (128*M)),
    eventually_ge_atTop 1] with i hpi hp hl hi
  change 32 ≤ (p i:ℝ) at hp
  change 128*M < log (p i) at hl
  change ((Nat.primeCounting ⌊(p i:ℝ)⌋₊):ℝ) ≤ (log 4+1)*(p i)/log (p i) at hpi
  have lp : 0 < log (p i) := by linarith
  have eq : Nat.primeCounting (p i) = i := by
    unfold Nat.primeCounting Nat.primeCounting' p
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  rw [Nat.floor_natCast,eq] at hpi
  have hb : (i:ℝ)*log (p i) ≤ 4*p i := by
    refine ((le_div_iff₀ lp).mp hpi).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity)
  have hd : ((i:ℝ)*log (p i))^2 ≤ (4*(p i:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) hb _
  have hh := (Chebyshev.psi_ge ((p i)^2)).trans (Chebyshev.psi_le_primeCounting_mul_log _)
  push_cast at hh
  rw [Real.log_pow] at hh
  push_cast at hh
  have hz : log ((p i:ℝ)^2+1) ≤ 2*(p i:ℝ)+1 := by
    calc
      _ ≤ log (((p i:ℝ)+1)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ ≤ _ := by
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)< (p i:ℝ)+1)]
  have hc : (p i:ℝ)^2 ≤ 8*(Nat.primeCounting ((p i)^2):ℝ)*log (p i) := by
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sq_nonneg (p i:ℝ)),sq_nonneg ((p i:ℝ)-32)]
  change M * (i:ℝ)^2 < Nat.primeCounting ((p i)^2)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (log (p i))^2 by positivity)
  calc
    _ ≤ 128*M * ((Nat.primeCounting ((p i)^2):ℝ)*log (p i)) := by
      nlinarith [mul_le_mul_of_nonneg_left hd hM.le,mul_le_mul_of_nonneg_left hc hM.le]
    _ < log (p i) * ((Nat.primeCounting ((p i)^2):ℝ)*log (p i)) := by
      apply mul_lt_mul_of_pos_right hl
      nlinarith
    _ = _ := by ring

