import OMAReductions.R_oeis_a088072_R1_H3_R1_H1_R1
import Mathlib

/-! Parity forces an odd exponent, an odd square root and a base congruent to seven modulo eight. -/

namespace UpperSquare

theorem residues (a b e : ℕ) (ha : 1 < a) (he : 3 ≤ e) (h : a^e+2=b^2) :
    Odd e ∧ a % 8 = 7 ∧ Odd b := by
  have ho : Odd e := by
    by_contra! hno
    obtain ⟨d, hd⟩ := Nat.not_odd_iff_even.mp hno
    rw [hd, ← two_mul, mul_comm 2 d, pow_mul] at h
    have hp : 0 < a^d := pow_pos (by omega) _
    have hb : a^d < b := by nlinarith
    nlinarith
  obtain ⟨k, hk⟩ := ho
  have ha' : Odd a := by
    by_contra hno
    obtain ⟨d, hd⟩ := Nat.not_odd_iff_even.mp hno
    have hdv : 4 ∣ a^e := (show 4 ∣ a^2 by rw [hd]; exact ⟨d^2, by ring⟩).trans
      (Nat.pow_dvd_pow _ (by omega))
    have hs : b^2 % 4 = 0 ∨ b^2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases b % 4 <;> decide
    omega
  have hb : Odd b := by
    have this : Odd (a^e) := ha'.pow
    obtain ⟨r,hr⟩ := this
    exact (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (show Odd (b^2) from ⟨r+1, by omega⟩)
  have hs (z : ℕ) (hz : Odd z) : z^2 ≡ 1 [MOD 8] := by
    change z^2 % 8 = 1 % 8
    rw [Nat.pow_mod]
    obtain ⟨t,ht⟩ := hz
    have hv : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
    rcases hv with h1|h1|h1|h1 <;> rw [h1]
  have hp : a^e ≡ a [MOD 8] := by
    rw [hk, pow_succ, pow_mul]
    simpa only [one_pow, one_mul] using ((hs a ha').pow k).mul_right a
  have hq := hs b hb
  unfold Nat.ModEq at hp hq
  exact ⟨⟨k,hk⟩,by omega,hb⟩

end UpperSquare

theorem OMA.solution : OMA.R_oeis_a088072_R1_H3_R1_H1_R1.H1 := UpperSquare.residues
