import OMAReductions.R_oeis_a376055_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Valuation of a sum from the valuations of the summands: factor out
`p ^ x` and `p ^ y`; if `x ≠ y` the bracket is prime to `p`, and if
`x = y` the valuation is `x` plus that of the sum of the cofactors. -/
theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H1
  intro p a b hp ha hb
  show padicValNat p a + (if padicValNat p a = padicValNat p b then
      padicValNat p (a / p ^ padicValNat p a + b / p ^ padicValNat p b) else 0) ≤
    padicValNat p (a + b) + (padicValNat p a - padicValNat p b)
  haveI : Fact p.Prime := ⟨hp⟩
  set x := padicValNat p a with hx
  set y := padicValNat p b with hy
  set u := a / p ^ x with hu
  set v := b / p ^ y with hv
  have ha_eq : a = p ^ x * u := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hb_eq : b = p ^ y * v := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hu_pos : 0 < u := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, mul_zero] at ha_eq
    omega
  have hv_pos : 0 < v := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, mul_zero] at hb_eq
    omega
  have hu_not : ¬ p ∣ u := by
    rintro ⟨k, hk⟩
    have hnd : ¬ p ^ (x + 1) ∣ a := by
      rw [hx]; exact pow_succ_padicValNat_not_dvd (by omega)
    apply hnd
    use k
    rw [ha_eq, hk, pow_succ]
    ring
  have hv_not : ¬ p ∣ v := by
    rintro ⟨k, hk⟩
    have hnd : ¬ p ^ (y + 1) ∣ b := by
      rw [hy]; exact pow_succ_padicValNat_not_dvd (by omega)
    apply hnd
    use k
    rw [hb_eq, hk, pow_succ]
    ring
  rcases lt_trichotomy x y with h | h | h
  · have hsum : a + b = p ^ x * (u + p ^ (y - x) * v) := by
      have hpy : p ^ y = p ^ x * p ^ (y - x) := by
        rw [← pow_add, Nat.add_sub_cancel' h.le]
      rw [ha_eq, hb_eq, hpy]; ring
    have hnot : ¬ p ∣ u + p ^ (y - x) * v := by
      intro hd
      apply hu_not
      have hpd : p ∣ p ^ (y - x) * v :=
        Dvd.dvd.mul_right (dvd_pow_self p (by omega : y - x ≠ 0)) v
      exact (Nat.dvd_add_left hpd).mp hd
    have hval : padicValNat p (a + b) = x := by
      rw [hsum, padicValNat.mul (pow_ne_zero x hp.ne_zero)
        (by positivity : u + p ^ (y - x) * v ≠ 0),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnot, add_zero]
    simp [h.ne, hval, Nat.sub_eq_zero_of_le h.le]
  · have hsum : a + b = p ^ y * (u + v) := by
      rw [ha_eq, hb_eq, h]; ring
    have hval : padicValNat p (a + b) = y + padicValNat p (u + v) := by
      rw [hsum, padicValNat.mul (pow_ne_zero y hp.ne_zero)
        (by omega : u + v ≠ 0), padicValNat.prime_pow]
    simp [h, hval]
  · have hsum : a + b = p ^ y * (p ^ (x - y) * u + v) := by
      have hpx : p ^ x = p ^ y * p ^ (x - y) := by
        rw [← pow_add, Nat.add_sub_cancel' h.le]
      rw [ha_eq, hb_eq, hpx]; ring
    have hnot : ¬ p ∣ p ^ (x - y) * u + v := by
      intro hd
      apply hv_not
      have hpd : p ∣ p ^ (x - y) * u :=
        Dvd.dvd.mul_right (dvd_pow_self p (by omega : x - y ≠ 0)) u
      exact (Nat.dvd_add_right hpd).mp hd
    have hval : padicValNat p (a + b) = y := by
      rw [hsum, padicValNat.mul (pow_ne_zero y hp.ne_zero)
        (by positivity : p ^ (x - y) * u + v ≠ 0),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnot, add_zero]
    simp [h.ne', hval]
    omega
