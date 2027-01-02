import OMAReductions.R_oeis_a087666_R1_H1_R1_H4_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro a b k ha hab hg
  let c := 3*(a/3+b/3)+a%3
  have ha' : c = a+3*(b/3) := by dsimp [c]; omega
  have hb' : c = b+3*(a/3) := by dsimp [c]; omega
  have hco : Nat.Coprime 3 c := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    rw [ha'] at this
    omega
  have hmul : c*(a/3) ≡ c*(b/3) [MOD 3^k] := by
    rw [show c*(a/3) = a*(a/3)+3*(a/3)*(b/3) by rw [ha']; ring,
        show c*(b/3) = b*(b/3)+3*(a/3)*(b/3) by rw [hb']; ring]
    exact hg.add_right _
  have h := Nat.ModEq.cancel_left_of_coprime (hco.pow_left k).gcd_eq_one hmul
  have h' := (h.mul_left' 3).add_right (a%3)
  rw [Nat.div_add_mod,hab,Nat.div_add_mod,← pow_succ'] at h'
  exact h'
