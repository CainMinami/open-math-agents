import OMAReductions.R_oeis_a238194_c2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a238194_c2

theorem OMA.solution : OMA.R_oeis_a238194_c2_R1_H1_R1.H2 := by
  intro n p hn hn' hp prime div
  have cop : (n-1).Coprime p := by
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by omega : 0 < n-1) h
    omega
  let a : ZMod (p*p) := (n : ZMod (p*p))-1
  have unit : IsUnit a := by
    have h := (ZMod.isUnit_iff_coprime (n-1) (p*p)).mpr (cop.mul_right cop)
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  let x : ZMod (p*p) := a⁻¹ * n
  have hx : a*x = n := by
    unfold x
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ unit, one_mul]
  refine ⟨x, hx, ?_⟩
  have eq : (v n : ZMod (p*p)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr div))
  unfold v at eq
  push_cast at eq
  have sub : a*(x-1) = 1 := by rw [mul_sub, hx, mul_one]; unfold a; ring
  apply (unit.pow n).mul_left_cancel
  rw [mul_zero]
  calc
    _ = (a*x)^n + (-1)^n * a^(n-1) * (a*(x-1)) := by
      rw [mul_add, ← mul_pow]
      congr 1
      rw [show a^n = a^(n-1)*a by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    _ = _ := by rw [hx, sub, mul_one]; exact eq
