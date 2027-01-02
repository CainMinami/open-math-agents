import OMAReductions.R_oeis_a353102_R1_H1_R1
import Mathlib

open Finset
open OMA.R_oeis_a353102_R1 (small_prime)

theorem OMA.solution : OMA.R_oeis_a353102_R1_H1_R1.H2 := by
  intro k p hp hp3
  have term (a : ℕ) (ha : 0 < a) (hlt : a < p) :
      a^k ≡ a^(k % (p-1)) [MOD p] := by
    have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)).symm
    have he := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    calc
      _ = a^(k % (p-1)) * (a^(p-1))^(k/(p-1)) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ _ [MOD p] := by
        simpa only [one_pow, mul_one] using
          (Nat.ModEq.refl (a^(k % (p-1)))).mul (he.pow (k/(p-1)))
  have h := ((term 2 (by decide) (by omega)).add (term 3 (by decide) hp3)).add_right 6
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, show _ % p = _ % p from h]
