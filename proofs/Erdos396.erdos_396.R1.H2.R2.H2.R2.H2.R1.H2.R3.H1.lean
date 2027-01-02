import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

-- Credit: @futurum-dev

open Finset Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro p k n hp hkn hdvd
  rw [← Finsupp.add_apply, ← Nat.factorization_mul (factorial_ne_zero _) (choose_pos hkn).ne',
    ← descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range,
    factorization_prod_apply fun i hi => by rw [mem_range] at hi; omega]
  refine (sum_le_sum (g := fun i => (i + 1).factorization p) fun i hi => ?_).trans ?_
  · rw [mem_range] at hi
    have h : p ^ min ((n - i).factorization p) (k + 1) ∣ i + 1 := by
      have := Nat.dvd_sub ((pow_dvd_pow p (min_le_right ((n - i).factorization p) _)).trans hdvd)
        ((pow_dvd_pow p (min_le_left _ (k + 1))).trans (ordProj_dvd (n - i) p))
      rwa [show n + 1 - (n - i) = i + 1 by omega] at this
    have := (hp.pow_dvd_iff_le_factorization (show i + 1 ≠ 0 by omega)).1 h
    have := factorization_lt p (show i + 1 ≠ 0 by omega)
    omega
  · rw [← factorization_prod_apply fun i _ => i.succ_ne_zero, prod_range_add_one_eq_factorial]
    have : Fact p.Prime := ⟨hp⟩
    rw [factorization_def _ hp]
    have := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
    have := Nat.le_mul_of_pos_left (padicValNat p (k + 1)!) (show 0 < p - 1 by have := hp.two_le; omega)
    omega
