import OMAStatements.S_mo_390480_c2
import Mathlib

namespace W390480

theorem binom {R : Type*} [CommRing R] (x y : R) (hy : y ^ 2 = 0) (k : ℕ) :
    (x + y) ^ (k + 1) = x ^ (k + 1) + ((k : R) + 1) * x ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((k : R) + 1) * x ^ k * hy

theorem pi_sq (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2 = 0) := by
  have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
  push_cast at this
  exact this

theorem wrap (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (r : ℕ) (hr0 : 0 < r) (hrp : r < p)
    (h2r : p < 2 * r) :
    ((2 * r - p : ℕ) : ZMod (p ^ 2)) ^ (p - 1) ≠ ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (p - 1) := by
  intro h
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  rw [Nat.cast_sub h2r.le, sub_eq_add_neg, show p - 1 = (p - 2) + 1 by omega,
    binom _ _ (by rw [neg_sq]; exact pi_sq p)] at h
  have hpm : ((p - 2 : ℕ) : ZMod (p ^ 2)) + 1 = (p : ZMod (p ^ 2)) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hpm] at h
  have h0 : ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (p - 2) * (p : ZMod (p ^ 2)) = 0 := by
    have hsq := pi_sq p
    linear_combination h + ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (p - 2) * hsq
  have h0' : (((2 * r) ^ (p - 2) * p : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, Nat.cast_pow]; exact h0
  rw [ZMod.natCast_eq_zero_iff, pow_two] at h0'
  have h0 := h0'
  have h1 : p ∣ (2 * r) ^ (p - 2) := Nat.dvd_of_mul_dvd_mul_right hp.pos h0
  have h2 : p ∣ 2 * r := hp.dvd_of_dvd_pow h1
  rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)
  · exact absurd (Nat.le_of_dvd hr0 h3) (by omega)

end W390480

theorem OMA.solution : type_of% @OMA.S_mo_390480_c2.main := by
  intro p hp hp2 hW n D D' hD hD'
  have := Fact.mk hp
  unfold OMA.S_mo_390480_c2.a at hD hD'
  set r := 2 ^ n % p with hr
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hr0 : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro h
    have h2 : p ∣ 2 ^ n := Nat.dvd_of_mod_eq_zero h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2))
  have hs : 2 ^ (n + 1) % p = (2 * r) % p := by
    rw [pow_succ, mul_comm, hr, Nat.mul_mod_mod]
  rw [hs] at hD'
  -- cast of the hypotheses into ZMod (p^2)
  have hDz : (2 : ZMod (p ^ 2)) ^ D = (r : ZMod (p ^ 2)) ^ (p - 1) := by
    have := (ZMod.natCast_eq_natCast_iff' (2 ^ D) (r ^ (p - 1)) (p ^ 2)).2 hD
    push_cast at this
    exact this
  have hD'z : (2 : ZMod (p ^ 2)) ^ D' = (((2 * r) % p : ℕ) : ZMod (p ^ 2)) ^ (p - 1) := by
    have := (ZMod.natCast_eq_natCast_iff' (2 ^ D') (((2 * r) % p) ^ (p - 1)) (p ^ 2)).2 hD'
    push_cast at this
    exact this
  -- reductions modulo p
  have hpp : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')
  have hrne : (r : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hr0 h) (by omega)
  have hsne : (((2 * r) % p : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h2 : p ∣ 2 * r := (Nat.dvd_iff_mod_eq_zero).2 (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ hp.pos))
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)
    · exact absurd (Nat.le_of_dvd hr0 h3) (by omega)
  set m := orderOf (2 : ZMod p) with hm
  have hmD : m ∣ D := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : 2 ^ D % p = r ^ (p - 1) % p := by
      rw [← Nat.mod_mod_of_dvd (2 ^ D) hpp, hD, Nat.mod_mod_of_dvd _ hpp]
    have := (ZMod.natCast_eq_natCast_iff' (2 ^ D) (r ^ (p - 1)) p).2 h1
    push_cast at this
    rw [this]
    exact ZMod.pow_card_sub_one_eq_one hrne
  have hmD' : m ∣ D' := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : 2 ^ D' % p = ((2 * r) % p) ^ (p - 1) % p := by
      rw [← Nat.mod_mod_of_dvd (2 ^ D') hpp, hD', Nat.mod_mod_of_dvd _ hpp]
    have := (ZMod.natCast_eq_natCast_iff' (2 ^ D') (((2 * r) % p) ^ (p - 1)) p).2 h1
    push_cast at this
    rw [this]
    exact ZMod.pow_card_sub_one_eq_one hsne
  have hmp : m ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hmp
    omega
  have hcop : Nat.Coprime p m := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by omega) (h.trans hmp)
    omega
  -- the order of 2 modulo p^2
  have hunit : IsUnit (2 : ZMod (p ^ 2)) := by
    have : IsUnit ((2 : ℕ) : ZMod (p ^ 2)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
    exact_mod_cast this
  have htot : (2 : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    have h := ZMod.pow_totient hunit.unit
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
    rwa [Nat.totient_prime_pow hp (by norm_num), show 2 - 1 = 1 by rfl, pow_one] at h
  have hord_dvd : orderOf (2 : ZMod (p ^ 2)) ∣ p * (p - 1) := orderOf_dvd_of_pow_eq_one htot
  have hfin : IsOfFinOrder (2 : ZMod (p ^ 2)) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨p * (p - 1), Nat.mul_pos hp.pos (by omega), htot⟩
  have hp_ord : p ∣ orderOf (2 : ZMod (p ^ 2)) := by
    by_contra h
    have hc : Nat.Coprime p (orderOf (2 : ZMod (p ^ 2))) := (Nat.Prime.coprime_iff_not_dvd hp).2 h
    have h1 : orderOf (2 : ZMod (p ^ 2)) ∣ p - 1 := hc.symm.dvd_of_dvd_mul_left hord_dvd
    have h2 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 h1
    apply hW
    have h3 : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by
      push_cast
      exact h2
    rw [ZMod.natCast_eq_natCast_iff'] at h3
    rw [h3]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have hord_pm : orderOf (2 : ZMod (p ^ 2)) ∣ p * m := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : (2 : ZMod p) ^ m = 1 := pow_orderOf_eq_one _
    have h2 : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rw [h1, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h2
    obtain ⟨t, ht⟩ := h2
    have h3 : 2 ^ m = p * t + 1 := by
      have := Nat.one_le_two_pow (n := m)
      omega
    have h4 : (2 : ZMod (p ^ 2)) ^ m = 1 + (p : ZMod (p ^ 2)) * t := by
      have := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) h3
      push_cast at this
      rw [this]; ring
    have hsq := W390480.pi_sq p
    have hb := W390480.binom (1 : ZMod (p ^ 2)) ((p : ZMod (p ^ 2)) * t)
      (by rw [mul_pow, hsq, zero_mul]) (p - 1)
    rw [show p - 1 + 1 = p by omega, Nat.cast_sub (by omega)] at hb
    push_cast at hb
    rw [pow_mul', h4, hb]
    linear_combination (t : ZMod (p ^ 2)) * hsq
  constructor
  · intro hforw
    by_contra hge'
    have hge : p ≤ 2 * r := Nat.le_of_not_lt hge'
    have hlt : p < 2 * r := by
      rcases Nat.lt_or_ge p (2 * r) with h | h
      · exact h
      · have h2 : 2 ∣ p := ⟨r, by omega⟩
        exact (hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2).symm).elim
    have hs2 : (2 * r) % p = 2 * r - p := by
      rw [Nat.mod_eq_sub_mod hge]
      exact Nat.mod_eq_of_lt (by omega)
    have hmod : D' ≡ D + (p - 1) [MOD orderOf (2 : ZMod (p ^ 2))] := by
      apply Nat.ModEq.of_dvd hord_pm
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      constructor
      · have h1 : D ≡ D' + 1 [MOD p] := hforw
        have h2 := h1.add_right (p - 1)
        rw [show D' + 1 + (p - 1) = D' + p by omega] at h2
        exact (h2.trans (Nat.add_modEq_right)).symm
      · exact (Nat.modEq_zero_iff_dvd.2 hmD').trans (Nat.modEq_zero_iff_dvd.2 (dvd_add hmD hmp)).symm
    have h1 : (2 : ZMod (p ^ 2)) ^ D' = (2 : ZMod (p ^ 2)) ^ (D + (p - 1)) :=
      hfin.pow_eq_pow_iff_modEq.2 hmod
    apply W390480.wrap p hp hp2 r hr0 hrp hlt
    calc ((2 * r - p : ℕ) : ZMod (p ^ 2)) ^ (p - 1)
        = (2 : ZMod (p ^ 2)) ^ D' := by rw [hD'z, hs2]
      _ = (2 : ZMod (p ^ 2)) ^ (D + (p - 1)) := h1
      _ = (2 : ZMod (p ^ 2)) ^ D * (2 : ZMod (p ^ 2)) ^ (p - 1) := pow_add _ _ _
      _ = (r : ZMod (p ^ 2)) ^ (p - 1) * (2 : ZMod (p ^ 2)) ^ (p - 1) := by rw [hDz]
      _ = ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (p - 1) := by push_cast; ring
  · intro h2r
    have hs2 : (2 * r) % p = 2 * r := Nat.mod_eq_of_lt h2r
    have h1 : (2 : ZMod (p ^ 2)) ^ D' = (2 : ZMod (p ^ 2)) ^ (D + (p - 1)) := by
      calc (2 : ZMod (p ^ 2)) ^ D' = ((2 * r : ℕ) : ZMod (p ^ 2)) ^ (p - 1) := by rw [hD'z, hs2]
        _ = (r : ZMod (p ^ 2)) ^ (p - 1) * (2 : ZMod (p ^ 2)) ^ (p - 1) := by push_cast; ring
        _ = (2 : ZMod (p ^ 2)) ^ D * (2 : ZMod (p ^ 2)) ^ (p - 1) := by rw [hDz]
        _ = (2 : ZMod (p ^ 2)) ^ (D + (p - 1)) := (pow_add _ _ _).symm
    have hmod : D' ≡ D + (p - 1) [MOD p] :=
      Nat.ModEq.of_dvd hp_ord (hfin.pow_eq_pow_iff_modEq.1 h1)
    have h2 := hmod.add_right 1
    rw [show D + (p - 1) + 1 = D + p by omega] at h2
    exact (h2.trans Nat.add_modEq_right).symm
