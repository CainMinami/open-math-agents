import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Maximize the candidate root and use the local square condition. -/

theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n p he hp ho x hbad
  have hx : 0 < x := Nat.mul_pos (by omega) (Nat.totient_pos.mpr ho.pos)
  have hodd : Odd (x^2+1) := by
    have hpe : Even (p+1) := by
      rw [Nat.even_iff] at he ⊢
      rw [Nat.odd_iff] at ho
      omega
    have hxe : Even x := hpe.mul_right _
    exact (hxe.pow_of_ne_zero (by decide : 2 ≠ 0)).add_one
  let q := (x^2+1).minFac
  have hq : q.Prime := Nat.minFac_prime (by
    have : 0 < x^2 := by positivity
    omega)
  have hd : q ∣ x^2+1 := Nat.minFac_dvd _
  have hn2 : q ≠ 2 := by
    intro h
    rw [h] at hd
    rw [Nat.odd_iff] at hodd
    omega
  have hq4 : q%4 = 1 := by
    let : Fact q.Prime := ⟨hq⟩
    have hs : (x : ZMod q)^2 = -1 := by
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at hh
      exact eq_neg_of_add_eq_zero_left hh
    have hne : q%4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp
      ⟨(x : ZMod q), by rw [← sq, hs]⟩
    have := hq.mod_two_eq_one_iff_ne_two.mpr hn2
    omega
  have hbound : x ≤ (n+1)^2/4 := by
    apply (Nat.mul_le_mul_left (p+1) (Nat.totient_le (n-p))).trans
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [show n+1 = (p+1) + (n-p) by omega]
    have hsq : 2*(p+1)*(n-p) ≤ (p+1)^2+(n-p)^2 := by
      zify
      nlinarith [sq_nonneg (((p:ℤ)+1) - (↑(n-p:ℕ):ℤ))]
    nlinarith
  exact ⟨q,hq,hq4,hbad.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hbound 2) _),hd⟩
