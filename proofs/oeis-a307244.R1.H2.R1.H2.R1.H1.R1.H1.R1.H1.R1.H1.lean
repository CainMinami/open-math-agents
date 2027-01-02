import OMAReductions.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Prime-divisor tests certify the exact period. -/

theorem certify_period :
    ∀ m d : ℕ, 0 < d → 3^d ≡ 1 [MOD m] →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬ 3^(d/p) ≡ 1 [MOD m]) →
    d = orderOf (3 : ZMod m) := by
  intro m d hd hpow hcheck
  let u := orderOf (3 : ZMod m)
  have hu : u ∣ d := by
    apply orderOf_dvd_of_pow_eq_one
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
    push_cast at he
    exact he
  obtain ⟨t,ht⟩ := hu
  by_cases h : t = 1
  · rw [ht,h,mul_one]
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨b,hb⟩ := hpt
  have he : d = p*(u*b) := by rw [ht,hb]; ring
  apply False.elim
  apply hcheck p hp ⟨u*b, he⟩
  rw [he, Nat.mul_div_cancel_left _ hp.pos, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_right _ _)

theorem OMA.solution : OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := certify_period
