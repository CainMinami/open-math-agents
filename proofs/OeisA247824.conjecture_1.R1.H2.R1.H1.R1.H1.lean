import OMAReductions.R_OeisA247824_conjecture_1_R1_H2_R1_H1_R1
import Mathlib

/-! An eventual linear upper bound for the logarithm at a crossing. -/

open ArithmeticFunction Finset Filter

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro n p
  obtain ⟨A,hA⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  obtain ⟨a,ha⟩ := exists_nat_gt A
  obtain ⟨b,hb⟩ := eventually_atTop.1
    (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (n+1)))
  refine ⟨a+b+p+2, ?_⟩
  intro k m hk hm x hr
  have hlo : k ≤ x := by
    have h := Nat.le_mul_of_pos_right (2*k) (by omega : 0 < m+n)
    unfold x
    omega
  have hm' : m-1 ≤ Nat.primeCounting x := by
    rw [← hr, Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.monotone_primeCounting' (by omega)
  have hc : n+1 ≤ Nat.primeCounting x := hb x (by omega)
  have hsize : x ≤ 4*k*Nat.primeCounting x := by
    have h := Nat.mul_le_mul_left (2*k) (by omega : m+n ≤ 2*Nat.primeCounting x)
    unfold x
    rw [show 2*k*(2*Nat.primeCounting x) = 4*k*Nat.primeCounting x by ring] at h
    exact (Nat.sub_le _ _).trans h
  have hl := Real.log_pos (show (1:ℝ) < x by exact_mod_cast (show 1 < x by omega))
  refine ⟨hl, ?_⟩
  have hw := hA (x:ℝ) (le_trans ha.le (by exact_mod_cast (show a ≤ x by omega)))
  rw [Nat.floor_natCast] at hw
  have hp : (0:ℝ) < x.primeCounting := by exact_mod_cast (show 0 < x.primeCounting by omega)
  apply le_of_mul_le_mul_left _ hp
  refine ((le_div_iff₀ hl).mp hw).trans ?_
  calc
    _ ≤ (Real.log 4 + 1) * (4*k*x.primeCounting) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) (by positivity)
    _ = _ := by ring
