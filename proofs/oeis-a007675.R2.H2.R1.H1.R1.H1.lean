import OMAReductions.R_oeis_a007675_R2_H2_R1_H1_R1
import Mathlib

/-! Fermat quotients at primorial residues. -/

open OMA.S_oeis_a007675

namespace Quotients

lemma lift_power {R : Type} [CommRing R] (a b : R) (hb : b*b = 0) (n : ℕ) :
    (a+b)^(n+1) = a^(n+1) + (n+1 : R)*a^n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+b), ih, pow_succ a (n+1), pow_succ a n, Nat.cast_succ]
    have hh : ((n : R)+1)*a^n*b*b = 0 := by rw [mul_assoc _ b b, hb, mul_zero]
    linear_combination hh

variable (q : ℕ) [Fact q.Prime]

lemma power_add (a t : ℕ) : (a + q*t)^q ≡ a^q [MOD q*q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have hq : (q : ZMod (q*q)) * q = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
  have hb : ((q : ZMod (q*q))*t)*(q*t) = 0 := by
    rw [mul_mul_mul_comm, hq, zero_mul]
  have hp := (Fact.out : q.Prime).pos
  have h := lift_power (a : ZMod (q*q)) (q*t) hb (q-1)
  rw [Nat.sub_add_cancel hp, Nat.cast_sub hp, Nat.cast_one, sub_add_cancel] at h
  rw [h, mul_mul_mul_comm (q : ZMod (q*q)), hq, zero_mul, add_zero]

def d (a : ℕ) := (a^q - a) / q

lemma reconstruct (a : ℕ) : a^q = a + q*d q a := by
  have hp := (Fact.out : q.Prime)
  have h : a ≡ a^q [MOD q] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_pow]
    exact (Int.ModEq.pow_prime_eq_self hp a).symm
  have ha : a ≤ a^q := Nat.le_self_pow hp.ne_zero a
  unfold d
  rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' ha).mp h), Nat.add_sub_of_le ha]

lemma product_d (a b : ℕ) : (d q (a*b) : ZMod q) = a * (d q b : ZMod q) + b * (d q a : ZMod q) := by
  have he : d q (a*b) = a*d q b + b*d q a + q*d q a*d q b := by
    apply Nat.eq_of_mul_eq_mul_left (Fact.out : q.Prime).pos
    apply Nat.add_left_cancel (n := a*b)
    rw [← reconstruct q (a*b), mul_pow, reconstruct q a, reconstruct q b]
    ring
  rw [he]
  push_cast
  rw [ZMod.natCast_self]
  ring

lemma shift_d (a t : ℕ) :
    (d q (a+q*t) : ZMod q) = (d q a : ZMod q) - t := by
  have h := power_add q a t
  rw [reconstruct q (a+q*t), reconstruct q a, add_assoc, ← mul_add] at h
  have h' : t + d q (a+q*t) ≡ d q a [MOD q] :=
    Nat.ModEq.mul_left_cancel' (Fact.out : q.Prime).ne_zero (Nat.ModEq.add_left_cancel' a h)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add] at h'
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h')

end Quotients

open Quotients

theorem OMA.solution : OMA.R_oeis_a007675_R2_H2_R1_H1_R1.H1 := by
  intro q _
  refine ⟨fun a => (d q a : ZMod q) / a, ?_, ?_⟩
  · intro a b ha hb
    dsimp only
    rw [product_d, Nat.cast_mul]
    field_simp
    ring
  · intro a t _
    dsimp only
    rw [shift_d, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, sub_div]
