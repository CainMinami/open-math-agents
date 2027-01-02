import OMAReductions.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A factorial tests all possible least factors below the cutoff. -/

private lemma factor_test {b n : ℕ} (hb : 1 ≤ b) (hn : b < n) (hu : n ≤ b^2) :
    (Nat.factorial b).Coprime n ↔ n.Prime := by
  rw [Nat.coprime_comm,Nat.coprime_factorial_iff (by omega : n ≠ 1)]
  constructor
  · intro h
    by_contra np
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) np
    have hlt : b^2 < n.minFac^2 := Nat.pow_lt_pow_left h (by decide)
    omega
  · intro h
    rwa [h.minFac_eq]

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro b t hb ht hi
  simp only [Nat.coprime_mul_iff_right, and_assoc]
  rw [factor_test hb (by omega : b < 6*t+1) (by omega),
      factor_test hb (by omega : b < 6*t+5) (by omega),
      factor_test hb (by omega : b < 12*t+5) (by omega),
      factor_test hb (by omega : b < 12*t+7) hi]
