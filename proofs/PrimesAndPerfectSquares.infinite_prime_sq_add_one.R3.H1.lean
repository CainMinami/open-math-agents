import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R3
import Mathlib

private lemma divisor_mod (k p : ℕ) (hp : p.Prime) (hd : p ∣ (2*k)^2 + 1) :
    p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have e : ((↑(2*k) : ZMod p)^2) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left e)
  have h2 : p ≠ 2 := by
    rintro rfl
    rw [show (2*k)^2 + 1 = 2 * (2*k^2) + 1 by ring] at hd
    omega
  have ho := hp.odd_of_ne_two h2
  rw [Nat.odd_iff] at ho
  omega

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R3.H1 := divisor_mod
