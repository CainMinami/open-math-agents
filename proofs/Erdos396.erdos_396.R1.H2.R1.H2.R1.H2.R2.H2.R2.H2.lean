import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2: the quadratic window
`(2c - 1) N ≤ 2c p²`, `(2c + 1) p² ≤ 2c N` for `N = p r` with `p`, `r` prime pins down `r`:
`p < r`, `c (r - p) < p`, `p ≤ 2c (r - p)` and `2c (r - p) ≤ r`.

Cancelling `p` gives `(2c - 1) r ≤ 2c p` and `(2c + 1) p ≤ 2c r`, which give everything but
`c (r - p) < p` directly. That inequality can only fail when `c = 1` and `r = 2 p`, which is
impossible because `r` is prime.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro c N p hc hp hr hd h1 h2
  obtain ⟨r, rfl⟩ := hd
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.mul_div_cancel_left r hp.pos, show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hr h1 ⊢
  have a : (2 * k + 1) * r ≤ (2 * k + 2) * p := Nat.le_of_mul_le_mul_left (by linarith) hp.pos
  have b : (2 * k + 3) * p ≤ (2 * k + 2) * r := Nat.le_of_mul_le_mul_left (by linarith) hp.pos
  have hpr : p < r := by
    by_contra h
    have := Nat.mul_le_mul_left (2 * k + 2) (not_lt.1 h)
    linarith [hp.pos]
  obtain ⟨t, rfl⟩ : ∃ t, r = p + t := ⟨r - p, by omega⟩
  rw [Nat.add_sub_cancel_left]
  refine ⟨trivial, hpr, ?_, by linarith, by linarith⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · by_contra h
    obtain rfl : t = p := by omega
    exact Nat.not_prime_mul (by norm_num) hp.ne_one (two_mul t ▸ hr)
  · nlinarith [Nat.mul_pos hk (by omega : 0 < t)]
