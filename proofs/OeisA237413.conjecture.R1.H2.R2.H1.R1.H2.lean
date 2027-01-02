import OMAReductions.R_OeisA237413_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-! The least divisor of a failing value forces a forbidden residue. -/

theorem OMA.solution : OMA.R_OeisA237413_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro r hr p hp hs
  by_contra! hbad
  let d := (p ^ 2 - 2).minFac
  have hp2 := hp.two_le
  have hbig : 4 ≤ p ^ 2 := by nlinarith
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdiv : d ∣ p ^ 2 - 2 := Nat.minFac_dvd _
  have hn : d ≠ 2 := by
    intro he
    rcases hp.eq_two_or_odd with h | h
    · subst p
      change 2 ^ 5 ≥ d ^ 11 at hbad
      rw [he] at hbad
      norm_num at hbad
    · rw [he] at hdiv
      have hh : (p ^ 2) % 2 = 1 := by rw [pow_two, Nat.mul_mod, h]
      omega
  let _ : Fact d.Prime := ⟨hd⟩
  have hz : ((p : ZMod d) ^ 2) = 2 := by
    have he := (ZMod.natCast_eq_zero_iff (p^2-2) d).mpr hdiv
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, sub_eq_zero] at he
    exact he
  have hc := (ZMod.exists_sq_eq_two_iff hn).mp ⟨(p : ZMod d), by rw [← hz, sq]⟩
  have hv := hs d hd hc hbad
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans (hr d hd hc).symm)).elim hv.1 hv.2
