import OMAStatements.S_mo_47974_c2
import Mathlib

namespace X4_47974
open OMA.S_mo_47974_c2

theorem two_ne {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)

/-- if `p = 3, 5` mod 8, then `2 ^ ((p - 1) / 2)` is not one -/
theorem half {p : ℕ} (hp : p.Prime) (h : p % 8 = 3 ∨ p % 8 = 5) : (2 : ZMod p) ^ (p / 2) ≠ 1 := by
  haveI := Fact.mk hp
  have h2 : p ≠ 2 := by omega
  rw [Ne, ← ZMod.euler_criterion p (two_ne hp h2), ZMod.exists_sq_eq_two_iff h2]
  omega

theorem small {p m : ℕ} (hm : 1 ≤ m) (h : ¬ p ∣ 2 ^ m - 1) : (2 : ZMod p) ^ m ≠ 1 := by
  intro h1
  apply h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [h1, sub_self]

theorem fourq {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hp : (4 * q + 1).Prime) : TwoPrimitive (4 * q + 1) := by
  haveI := Fact.mk hp
  have hodd := hq.eq_two_or_odd.resolve_left h2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [TwoPrimitive, Nat.add_sub_cancel]
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) ?_ fun l hl hd => ?_
  · have := ZMod.pow_card_sub_one_eq_one (two_ne hp (by omega))
    rwa [Nat.add_sub_cancel] at this
  · rcases (Nat.Prime.dvd_mul hl).1 hd with h | h
    · have hl2 : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from h))
      have := half hp (by omega)
      rwa [show (4 * q + 1) / 2 = 4 * q / l by rw [hl2]; omega] at this
    · have hlq : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).1 h
      rw [hlq, Nat.mul_div_cancel _ hq.pos]
      refine small (by norm_num) fun hdv => ?_
      have hle := Nat.le_of_dvd (by norm_num) hdv
      have : q = 3 := by omega
      subst this
      revert hdv; decide

theorem twoq {q : ℕ} (hq : q.Prime) (h4 : q % 4 = 1) (hp : (2 * q + 1).Prime) : TwoPrimitive (2 * q + 1) := by
  haveI := Fact.mk hp
  have hq3 : 5 ≤ q := by have := hq.two_le; omega
  rw [TwoPrimitive, Nat.add_sub_cancel]
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) ?_ fun l hl hd => ?_
  · have := ZMod.pow_card_sub_one_eq_one (two_ne hp (by omega))
    rwa [Nat.add_sub_cancel] at this
  · rcases (Nat.Prime.dvd_mul hl).1 hd with h | h
    · have hl2 : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h
      have := half hp (by omega)
      rwa [show (2 * q + 1) / 2 = 2 * q / l by rw [hl2]; omega] at this
    · have hlq : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).1 h
      rw [hlq, Nat.mul_div_cancel _ hq.pos]
      refine small (by norm_num) fun hdv => ?_
      have hle := Nat.le_of_dvd (by norm_num) hdv
      omega

end X4_47974

open X4_47974 OMA.S_mo_47974_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_47974_c2.main := by
  refine ⟨fun p hp h2 h => ?_, fun q hq h2 hp => fourq hq h2 hp, fun q hq h4 hp => twoq hq h4 hp, fun hinf => ?_⟩
  · haveI := Fact.mk hp
    by_contra hc
    have hodd := hp.eq_two_or_odd.resolve_left h2
    have h3 : (2 : ZMod p) ^ (p / 2) = 1 := by
      rw [← ZMod.euler_criterion p (two_ne hp h2), ZMod.exists_sq_eq_two_iff h2]; omega
    have h4 := orderOf_dvd_of_pow_eq_one h3
    rw [h] at h4
    have hp2 := hp.two_le
    have := Nat.le_of_dvd (by omega) h4
    omega
  · refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨q, ⟨hq, h⟩, hBq⟩ := hinf.exists_gt B
    rcases h with ⟨h2, hp⟩ | ⟨h4, hp⟩
    · have := hB ⟨hp, fourq hq h2 hp⟩
      omega
    · have := hB ⟨hp, twoq hq h4 hp⟩
      omega
