import OMAReductions.R_oeis_a300286_R1_H1_R1
import Mathlib

/-! A uniform bound for each of the three step types. -/

open OMA.S_oeis_a300286 Function Finset

private theorem scaled (x y c t : ℕ) (hy : 100*y ≤ c*x)
    (hc : c^100 ≤ 2^t*100^100) :
    2^100*y^100 ≤ 2^(100+t)*x^100 := by
  have h := Nat.pow_le_pow_left hy 100
  rw [mul_pow,mul_pow] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 100^100)
  calc
    _ = 2^100 * (100^100*y^100) := by ring
    _ ≤ 2^100 * ((2^t*100^100)*x^100) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ hc))
    _ = _ := by rw [pow_add]; ring

theorem local300 : ∀ x : ℕ, 100 ≤ x →
    2^100 * (step 2 x)^100 ≤
      2^(if x%2 = 0 then 0 else if x.Prime then 201 else 259) * x^100 := by
  intro x hx
  rw [step]
  split_ifs with h h'
  · rw [← mul_pow, show 2*(x/2) = x by omega, pow_zero, one_mul]
  · exact scaled x _ 201 101 (by omega) (by decide +kernel)
  · rw [show (259:ℕ) = 100+159 by rfl]
    exact scaled x _ 301 159 (by omega) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a300286_R1_H1_R1.H1 := local300
