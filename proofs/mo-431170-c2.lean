import OMAStatements.S_mo_431170_c2
import Mathlib

namespace W3eEuclid

open OMA.S_mo_431170_c2

theorem xgcd_spec : ∀ a b : ℕ, (a : ℤ) * (xgcd a b).1 + (b : ℤ) * (xgcd a b).2 = (Nat.gcd a b : ℤ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [xgcd]; simp
    · have hlt : b % a < a := Nat.mod_lt b ha
      have hrec := ih (b % a) hlt a
      rw [xgcd, dif_neg (Nat.pos_iff_ne_zero.mp ha)]
      simp only
      rw [Nat.gcd_rec a b]
      rw [← hrec]
      have hdm : (b : ℤ) = (a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod b a).symm
      rw [hdm]
      ring

theorem solvable_iff (a b c : ℕ) :
    (∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = c) ↔ Nat.gcd a b ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have h2 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    have h3 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (c : ℤ) := by
      rw [← h]; exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
    exact Int.natCast_dvd_natCast.mp h3
  · rintro ⟨k, hk⟩
    refine ⟨(xgcd a b).1 * k, (xgcd a b).2 * k, ?_⟩
    have := xgcd_spec a b
    rw [hk]; push_cast
    rw [← this]; ring

end W3eEuclid

open OMA.S_mo_431170_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_431170_c2.main := by
  refine ⟨W3eEuclid.xgcd_spec, ?_, ?_⟩
  · intro a b c p hp
    unfold solve at hp
    split_ifs at hp with hd
    · cases hp
      obtain ⟨k, hk⟩ := hd
      have hg := W3eEuclid.xgcd_spec a b
      rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h0 | hpos
      · rw [h0, zero_mul] at hk
        subst hk
        simp
      · have hck : c / Nat.gcd a b = k := by rw [hk]; exact Nat.mul_div_cancel_left k hpos
        simp only
        rw [hck, hk]; push_cast
        rw [← hg]; ring
  · intro a b c
    rw [W3eEuclid.solvable_iff]
    unfold solve
    split_ifs with hd <;> simp [hd]
