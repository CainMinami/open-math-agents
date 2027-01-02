import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R4
import Mathlib

/-
# Gauss Biquadratic Reciprocity Cunningham Theorem for New Mersenne Conjecture (Prime Exponents)

Proves `OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R4.H2`:
for every prime `p ≥ 11` with `p % 48 ∉ {13, 17, 19, 31}`, `¬ (2 * p + 1).Prime`, and
`q = 8 * p + 1 = a^2 + 64 * c^2` prime, proves `(2 : ZMod q) ^ (2 * p) = 1` via
`s = -a / (8c)`, `2 = (-s) * (1 + s)^2`, and `jacobiSym` quadratic reciprocity, and
concludes `NewMersenneConjectureStatement p`.
-/

open Mersenne Finset
open OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R4

namespace MersenneQuarticH2

/-- Gauss Biquadratic Reciprocity for 2 (1828): if `q` is an odd prime and `q = a^2 + 64 * c^2`,
then `(2 : ZMod q) ^ ((q - 1) / 4) = 1`. -/
theorem two_pow_quartic_of_sq_add_64 {q a c : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hrep : q = a ^ 2 + 64 * c ^ 2) :
    (2 : ZMod q) ^ ((q - 1) / 4) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have ha_odd : Odd a := by
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have ha2 : a % 2 = 1 := by
      have hsq2 : (a ^ 2) % 2 = 1 := by omega
      rw [sq, Nat.mul_mod] at hsq2
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · simp [h0] at hsq2
      · exact h1
    exact Nat.odd_iff.mpr ha2
  have ha_pos : 0 < a := by obtain ⟨t, ht⟩ := ha_odd; omega
  have hc_pos : 0 < c := by
    by_contra hc0
    have : c = 0 := by omega
    rw [this] at hrep
    have hsq : q = a * a := by rw [hrep]; ring
    rcases hq.eq_one_or_self_of_dvd a ⟨a, hsq⟩ with h1 | hself
    · rw [h1] at hsq; omega
    · rw [hself] at hsq; nlinarith
  set b : ℕ := 8 * c
  have hq_ab : q = a ^ 2 + b ^ 2 := by rw [hrep]; simp only [b]; ring
  have hq_mod8 : q % 8 = 1 := by
    obtain ⟨t, rfl⟩ := ha_odd
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    have hev : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
    obtain ⟨u, hu⟩ := hev
    omega
  have hq_mod4 : q % 4 = 1 := by omega
  have hcop_ab : Nat.Coprime a b := by
    by_contra hnc
    set g := Nat.gcd a b
    have hg1 : 1 < g := by
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
      have : g ≠ 1 := hnc
      omega
    have hg2 : g ^ 2 ∣ q := by
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
      obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
      refine ⟨a' ^ 2 + b' ^ 2, ?_⟩
      calc q = a ^ 2 + b ^ 2 := hq_ab
        _ = (g * a') ^ 2 + (g * b') ^ 2 := by rw [← ha', ← hb']
        _ = g ^ 2 * (a' ^ 2 + b' ^ 2) := by ring
    have hg_dvd : g ∣ q := dvd_trans (dvd_pow_self g (by decide)) hg2
    rcases hq.eq_one_or_self_of_dvd g hg_dvd with h1 | hself
    · omega
    · rw [hself] at hg2
      have := Nat.le_of_dvd hq.pos hg2
      nlinarith [hq.two_le]
  have hb_lt_q : b < q := by nlinarith
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff b q).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set s : ZMod q := -(a : ZMod q) * (b : ZMod q)⁻¹
  have hs2 : s ^ 2 = -1 := by
    have hab0 : (a : ZMod q) ^ 2 + (b : ZMod q) ^ 2 = 0 := by
      have : ((a ^ 2 + b ^ 2 : ℕ) : ZMod q) = 0 := by
        rw [← hq_ab, ZMod.natCast_self]
      push_cast at this
      exact this
    simp only [s]
    field_simp [hb_ne]
    linear_combination hab0
  have htwo_eq : (2 : ZMod q) = (-s) * (1 + s) ^ 2 := by
    linear_combination (2 + s) * hs2
  have hpow_split : (2 : ZMod q) ^ ((q - 1) / 4) =
      (-s) ^ ((q - 1) / 4) * (1 + s) ^ ((q - 1) / 2) := by
    rw [htwo_eq, mul_pow, ← pow_mul]
    congr 2
    omega
  have hfac1 : (-s) ^ ((q - 1) / 4) = (-1 : ZMod q) ^ ((q - 1) / 8) := by
    have hdiv : (q - 1) / 4 = 2 * ((q - 1) / 8) := by omega
    rw [hdiv, pow_mul, neg_sq, hs2]
  have h1s : (1 : ZMod q) + s = (((b : ℤ) - (a : ℤ) : ℤ) : ZMod q) * (b : ZMod q)⁻¹ := by
    simp only [s]
    push_cast
    field_simp [hb_ne]
    ring
  have hhalf : q / 2 = (q - 1) / 2 := by omega
  have hleg_b : (b : ZMod q) ^ ((q - 1) / 2) = 1 := by
    have hcast : ((legendreSym q (b : ℤ) : ℤ) : ZMod q) = (b : ZMod q) ^ ((q - 1) / 2) := by
      rw [← hhalf, legendreSym.eq_pow]; simp
    rw [← hcast]
    have hjb : jacobiSym (b : ℤ) q = 1 := by
      obtain ⟨e, m, hm_odd, hb_eq⟩ : ∃ e m : ℕ, Odd m ∧ b = 2 ^ e * m := by
        refine ⟨b.factorization 2, b / 2 ^ (b.factorization 2), ?_, ?_⟩
        · have hb0 : b ≠ 0 := by omega
          have hnot2 : ¬ 2 ∣ b / 2 ^ (b.factorization 2) := Nat.not_dvd_ordCompl Nat.prime_two hb0
          exact Nat.odd_iff.mpr (by omega)
        · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b 2)).symm
      rw [hb_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left]
      have h2q : jacobiSym 2 q = 1 := by
        have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
        rw [jacobiSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hq_mod8, hq2]
      rw [h2q, one_pow, one_mul]
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq_mod4]
      have hmod_m : (q : ℤ) % (m : ℤ) = ((a : ℤ) ^ 2) % (m : ℤ) := by
        have h1 : (q : ℤ) = (a : ℤ) ^ 2 + (2 ^ e : ℤ) ^ 2 * (m : ℤ) ^ 2 := by
          have : q = a ^ 2 + (2 ^ e * m) ^ 2 := by rw [← hb_eq]; exact hq_ab
          exact_mod_cast (by rw [this]; ring : q = a ^ 2 + (2 ^ e) ^ 2 * m ^ 2)
        rw [h1]
        have : (a : ℤ) ^ 2 + (2 ^ e : ℤ) ^ 2 * (m : ℤ) ^ 2 =
            (a : ℤ) ^ 2 + (m : ℤ) * ((2 ^ e : ℤ) ^ 2 * (m : ℤ)) := by ring
        rw [this, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left (q : ℤ) m, hmod_m, ← jacobiSym.mod_left, jacobiSym.pow_left]
      have hcop_am : Nat.Coprime a m := hcop_ab.coprime_dvd_right ⟨2 ^ e, by rw [hb_eq]; ring⟩
      have hj_ne : jacobiSym (a : ℤ) m ≠ 0 := by
        intro h0
        have := (jacobiSym.eq_zero_iff (a := (a : ℤ)) (b := m)).mp h0
        have hcop_z : IsCoprime (a : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_am
        have hgcd : Int.gcd (a : ℤ) (m : ℤ) = 1 := by simpa using hcop_am
        rw [hgcd] at this
        exact absurd this.2 (by decide)
      rcases jacobiSym.trichotomy (a : ℤ) m with h | h | h
      · exact absurd h hj_ne
      · rw [h]; norm_num
      · rw [h]; norm_num
    have hleg_eq : legendreSym q (b : ℤ) = jacobiSym (b : ℤ) q :=
      jacobiSym.legendreSym.to_jacobiSym q (b : ℤ)
    rw [hleg_eq, hjb]
    simp
  have hleg_ba : (((b : ℤ) - (a : ℤ) : ℤ) : ZMod q) ^ ((q - 1) / 2) =
      (-1 : ZMod q) ^ ((q - 1) / 8) := by
    set d : ℕ := if a ≤ b then b - a else a - b
    have hd_odd : Odd d := by
      have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
      have hb2 : b % 2 = 0 := by simp only [b]; omega
      simp only [d]
      split_ifs <;> exact Nat.odd_iff.mpr (by omega)
    have hd_sq : (d : ℤ) ^ 2 = ((b : ℤ) - (a : ℤ)) ^ 2 := by
      simp only [d]
      split_ifs with h
      · rw [Nat.cast_sub h]
      · rw [Nat.cast_sub (by omega)]; ring
    have hd_pow : (((b : ℤ) - (a : ℤ) : ℤ) : ZMod q) ^ ((q - 1) / 2) =
        ((d : ℤ) : ZMod q) ^ ((q - 1) / 2) := by
      have heven : Even ((q - 1) / 2) := ⟨(q - 1) / 4, by omega⟩
      by_cases h : a ≤ b
      · have : (d : ℤ) = (b : ℤ) - (a : ℤ) := by simp only [d, if_pos h]; exact Nat.cast_sub h
        rw [this]
      · have : (d : ℤ) = -((b : ℤ) - (a : ℤ)) := by
          simp only [d, if_neg h]; rw [Nat.cast_sub (by omega)]; ring
        rw [this, Int.cast_neg, heven.neg_pow]
    rw [hd_pow]
    have hcast : ((legendreSym q (d : ℤ) : ℤ) : ZMod q) = ((d : ℤ) : ZMod q) ^ ((q - 1) / 2) := by
      rw [← hhalf, legendreSym.eq_pow]
    rw [← hcast]
    have hjd : jacobiSym (d : ℤ) q = jacobiSym 2 d := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hd_odd hq_mod4]
      have h2d_mul : jacobiSym 2 d * jacobiSym (q : ℤ) d = 1 := by
        rw [← jacobiSym.mul_left]
        have h2q : (2 : ℤ) * (q : ℤ) = ((a : ℤ) + (b : ℤ)) ^ 2 + (d : ℤ) ^ 2 := by
          have hq_z : (q : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hq_ab
          linear_combination 2 * hq_z - hd_sq
        have hmod_d : ((2 : ℤ) * (q : ℤ)) % (d : ℤ) = (((a : ℤ) + (b : ℤ)) ^ 2) % (d : ℤ) := by
          rw [h2q, sq (d : ℤ), Int.add_mul_emod_self_left]
        rw [jacobiSym.mod_left ((2 : ℤ) * (q : ℤ)) d, hmod_d, ← jacobiSym.mod_left, jacobiSym.pow_left]
        have hcop_sum : Nat.Coprime (a + b) d := by
          by_contra hnc
          set g := Nat.gcd (a + b) d
          have hg1 : 1 < g := by
            have hg0 : 0 < g := Nat.gcd_pos_of_pos_left d (by omega)
            have : g ≠ 1 := hnc
            omega
          have hgd : g ∣ d := Nat.gcd_dvd_right _ _
          have hgs : g ∣ a + b := Nat.gcd_dvd_left _ _
          have hg_odd : Odd g := hd_odd.of_dvd_nat hgd
          have hg_2a : g ∣ 2 * a := by
            simp only [d] at hgd
            split_ifs at hgd with h
            · have : 2 * a = (a + b) - (b - a) := by omega
              rw [this]; exact Nat.dvd_sub hgs hgd
            · have : 2 * a = (a + b) + (a - b) := by omega
              rw [this]; exact dvd_add hgs hgd
          have hg_2b : g ∣ 2 * b := by
            simp only [d] at hgd
            split_ifs at hgd with h
            · have : 2 * b = (a + b) + (b - a) := by omega
              rw [this]; exact dvd_add hgs hgd
            · have : 2 * b = (a + b) - (a - b) := by omega
              rw [this]; exact Nat.dvd_sub hgs hgd
          have hg_cop2 : Nat.Coprime g 2 := Nat.coprime_two_right.mpr hg_odd
          have hga : g ∣ a := hg_cop2.dvd_of_dvd_mul_left hg_2a
          have hgb : g ∣ b := hg_cop2.dvd_of_dvd_mul_left hg_2b
          have hg_ab : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
          rw [hcop_ab] at hg_ab
          have := Nat.le_of_dvd (by decide) hg_ab
          omega
        have hj_ne : jacobiSym ((a : ℤ) + (b : ℤ)) d ≠ 0 := by
          intro h0
          have := (jacobiSym.eq_zero_iff (a := ((a : ℤ) + (b : ℤ))) (b := d)).mp h0
          have hgcd : Int.gcd ((a : ℤ) + (b : ℤ)) (d : ℤ) = 1 := by
            rw [show ((a : ℤ) + (b : ℤ)) = ((a + b : ℕ) : ℤ) by push_cast; rfl,
              Int.gcd_natCast_natCast]
            exact hcop_sum
          rw [hgcd] at this
          exact absurd this.2 (by decide)
        rcases jacobiSym.trichotomy ((a : ℤ) + (b : ℤ)) d with h | h | h
        · exact absurd h hj_ne
        · rw [h]; norm_num
        · rw [h]; norm_num
      have hj2_sq : jacobiSym 2 d * jacobiSym 2 d = 1 := by
        rw [jacobiSym.at_two hd_odd, ZMod.χ₈_nat_eq_if_mod_eight]
        have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd_odd
        have : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
        rcases this with h | h | h | h <;> simp [h, hd2]
      calc jacobiSym (q : ℤ) d = (jacobiSym 2 d * jacobiSym 2 d) * jacobiSym (q : ℤ) d := by
            rw [hj2_sq, one_mul]
        _ = jacobiSym 2 d * (jacobiSym 2 d * jacobiSym (q : ℤ) d) := by ring
        _ = jacobiSym 2 d := by rw [h2d_mul, mul_one]
    have hleg_eq : legendreSym q (d : ℤ) = jacobiSym (d : ℤ) q :=
      jacobiSym.legendreSym.to_jacobiSym q (d : ℤ)
    rw [hleg_eq, hjd, jacobiSym.at_two hd_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    -- Compare `d % 8` with `(q - 1) / 8 % 2`: since `b = 8c`, `d ≡ ±a (mod 8)` and `q = a^2 + 64 c^2`!
    have ha_mod8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
      have := Nat.odd_iff.mp ha_odd; omega
    have hq_parity : (q - 1) / 8 % 2 = if a % 8 = 1 ∨ a % 8 = 7 then 0 else 1 := by
      have hq16 : q % 16 = (a ^ 2) % 16 := by
        rw [hrep]; omega
      have ha16 : (a ^ 2) % 16 = if a % 8 = 1 ∨ a % 8 = 7 then 1 else 9 := by
        have h : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 7 ∨
            a % 16 = 9 ∨ a % 16 = 11 ∨ a % 16 = 13 ∨ a % 16 = 15 := by
          have := Nat.odd_iff.mp ha_odd; omega
        rcases h with h | h | h | h | h | h | h | h
        · have h8 : a % 8 = 1 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 3 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 5 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 7 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 1 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 3 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 5 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
        · have h8 : a % 8 = 7 := by omega
          rw [sq, Nat.mul_mod, h]; simp [h8]
      split_ifs at ha16 ⊢ <;> omega
    have hd_mod8 : (d % 8 = 1 ∨ d % 8 = 7) ↔ (a % 8 = 1 ∨ a % 8 = 7) := by
      simp only [d, b]
      split_ifs <;> omega
    have hd_cases : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by
      have := Nat.odd_iff.mp hd_odd; omega
    have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd_odd
    rcases ha_mod8 with ha1 | ha3 | ha5 | ha7
    · have hq0 : (q - 1) / 8 % 2 = 0 := by rw [hq_parity]; simp [ha1]
      have hd17 : d % 8 = 1 ∨ d % 8 = 7 := hd_mod8.mpr (Or.inl ha1)
      have hev : Even ((q - 1) / 8) := Nat.even_iff.mpr hq0
      rw [hev.neg_one_pow]
      rcases hd17 with h | h <;> simp [h, hd2]
    · have hq1 : (q - 1) / 8 % 2 = 1 := by rw [hq_parity]; simp [ha3]
      have hd35 : d % 8 = 3 ∨ d % 8 = 5 := by
        have hnot : ¬ (d % 8 = 1 ∨ d % 8 = 7) := mt hd_mod8.mp (by omega)
        omega
      have hod : Odd ((q - 1) / 8) := Nat.odd_iff.mpr hq1
      rw [hod.neg_one_pow]
      rcases hd35 with h | h <;> simp [h, hd2]
    · have hq1 : (q - 1) / 8 % 2 = 1 := by rw [hq_parity]; simp [ha5]
      have hd35 : d % 8 = 3 ∨ d % 8 = 5 := by
        have hnot : ¬ (d % 8 = 1 ∨ d % 8 = 7) := mt hd_mod8.mp (by omega)
        omega
      have hod : Odd ((q - 1) / 8) := Nat.odd_iff.mpr hq1
      rw [hod.neg_one_pow]
      rcases hd35 with h | h <;> simp [h, hd2]
    · have hq0 : (q - 1) / 8 % 2 = 0 := by rw [hq_parity]; simp [ha7]
      have hd17 : d % 8 = 1 ∨ d % 8 = 7 := hd_mod8.mpr (Or.inr ha7)
      have hev : Even ((q - 1) / 8) := Nat.even_iff.mpr hq0
      rw [hev.neg_one_pow]
      rcases hd17 with h | h <;> simp [h, hd2]
  rw [hpow_split, hfac1, h1s, mul_pow, inv_pow, hleg_b, inv_one, mul_one, hleg_ba, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

end MersenneQuarticH2

theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R4.H2 := by
  intro p hp hp11 _hnsg h13 h17 h19 h31 hq ⟨a, c, hrep⟩
  have hns : ¬ Mersenne.Nat.IsSpecialForm p :=
    not_isSpecialForm_of_mod48 hp hp11 h13 h17 h19 h31
  have hbound := two_pow_add_one_gt_twentyfour_mul_add_six hp11
  have hpow := MersenneQuarticH2.two_pow_quartic_of_sq_add_64 hq (by omega) hrep
  have hdiv : (8 * p + 1 - 1) / 4 = 2 * p := by omega
  rw [hdiv] at hpow
  exact nmc_of_not_special_of_cunningham_factor hp hp11 hns hq (by omega) (by omega) hpow
