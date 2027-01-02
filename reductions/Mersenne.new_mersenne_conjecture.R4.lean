import FormalConjectures.Wikipedia.Mersenne
import Mathlib

/-
# Bateman-Selfridge-Wagstaff New Mersenne Conjecture via Mod-48 Exclusion and Cunningham Factors

Unconditionally proves in this reduction:
1. Composite odd exponents and `p = 1` via `Mersenne.new_mersenne_conjecture_of_prime`.
2. Small odd primes `p = 3, 5, 7` (where all three conditions hold).
3. Exact mod-48 classification of `Mersenne.Nat.IsSpecialForm`: for every prime `p ≥ 11`,
   `p.IsSpecialForm → p % 48 ∈ {13, 17, 19, 31}`, unconditionally ruling out 75% of all
   primes from being of special form `2^k ± 1` or `4^k ± 3`.
4. Shared Cunningham-factor bridge `nmc_of_not_special_of_cunningham_factor`: for any prime
   `p ≥ 11` with `¬ p.IsSpecialForm`, any prime `q` with `3 < q < (2^p + 1) / 3` and
   `(2 : ZMod q) ^ (2 * p) = 1` proves `NewMersenneConjectureStatement p`.

Zero-over-strengthening split of primes `p ≥ 11`:
- `H1`: Euler-Sophie Germain theorem (all Sophie Germain primes `p ≥ 11` with `(2 * p + 1).Prime`).
- `H2`: Gauss cubic and biquadratic reciprocity Cunningham theorem (`p % 48 ∉ {13, 17, 19, 31}`,
  `¬ (2 * p + 1).Prime`, and either `q = 6p + 1 = x^2 + 27y^2` or `q = 8p + 1 = x^2 + 64y^2` prime).
- `H3`: Exact complementary open core (zero over-strengthening).
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_R4

open Mersenne

/-- Euler-Sophie Germain family: all Sophie Germain primes `p ≥ 11`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → (2 * p + 1).Prime →
    Mersenne.NewMersenneConjectureStatement p

/-- Gauss cubic and biquadratic reciprocity Cunningham family (`p ≥ 11`, non-special mod 48). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ (2 * p + 1).Prime →
    p % 48 ≠ 13 → p % 48 ≠ 17 → p % 48 ≠ 19 → p % 48 ≠ 31 →
    (((6 * p + 1).Prime ∧ ∃ x y : ℕ, 6 * p + 1 = x ^ 2 + 27 * y ^ 2) ∨
     ((8 * p + 1).Prime ∧ ∃ x y : ℕ, 8 * p + 1 = x ^ 2 + 64 * y ^ 2)) →
    Mersenne.NewMersenneConjectureStatement p

/-- Open core: literal specialization to primes `p ≥ 11` outside `H1` and `H2`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ (2 * p + 1).Prime →
    (p % 48 = 13 ∨ p % 48 = 17 ∨ p % 48 = 19 ∨ p % 48 = 31 ∨
     (¬ ((6 * p + 1).Prime ∧ ∃ x y : ℕ, 6 * p + 1 = x ^ 2 + 27 * y ^ 2) ∧
      ¬ ((8 * p + 1).Prime ∧ ∃ x y : ℕ, 8 * p + 1 = x ^ 2 + 64 * y ^ 2))) →
    Mersenne.NewMersenneConjectureStatement p

end OMA.R_Mersenne_new_mersenne_conjecture_R4

namespace OMA.R_Mersenne_new_mersenne_conjecture_R4

open Mersenne

lemma two_pow_mod_48 {k : ℕ} (hk : 4 ≤ k) :
    (Even k → 2 ^ k % 48 = 16) ∧ (Odd k → 2 ^ k % 48 = 32) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    constructor
    · intro _; decide
    · intro h; exfalso; exact (by decide : ¬ Odd (4 + 0)) h
  | succ m ih =>
    have hpow : 2 ^ (4 + (m + 1)) = 2 * 2 ^ (4 + m) := by ring
    constructor
    · intro he
      have ho : Odd (4 + m) := by
        obtain ⟨t, ht⟩ := he
        exact ⟨t - 1, by omega⟩
      have hm := ih.2 ho
      omega
    · intro ho
      have he : Even (4 + m) := by
        obtain ⟨t, ht⟩ := ho
        exact ⟨t, by omega⟩
      have hm := ih.1 he
      omega

lemma four_pow_mod_48 {k : ℕ} (hk : 2 ≤ k) : 4 ^ k % 48 = 16 := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4]
  exact (two_pow_mod_48 (by omega)).1 ⟨k, by ring⟩

/-- Exact mod-48 classification: every prime `p ≥ 11` of special form `2^k ± 1` or `4^k ± 3`
satisfies `p % 48 ∈ {13, 17, 19, 31}`. -/
theorem mod48_of_isSpecialForm {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hs : Mersenne.Nat.IsSpecialForm p) :
    p % 48 = 13 ∨ p % 48 = 17 ∨ p % 48 = 19 ∨ p % 48 = 31 := by
  obtain ⟨k, h1 | h2 | h3 | h4⟩ := hs
  · have hk4 : 4 ≤ k := by
      by_contra hlt
      have : k ≤ 3 := by omega
      interval_cases k <;> omega
    rcases Nat.even_or_odd k with he | ho
    · right; left
      have h16 := (two_pow_mod_48 hk4).1 he
      omega
    · exfalso
      have h32 := (two_pow_mod_48 hk4).2 ho
      have h3dvd : 3 ∣ p := by omega
      have h3eq := (hp.eq_one_or_self_of_dvd 3 h3dvd).resolve_left (by decide)
      omega
  · have hk4 : 4 ≤ k := by
      by_contra hlt
      have : k ≤ 3 := by omega
      interval_cases k <;> omega
    have hpow_ge : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk4
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      have h16 := (two_pow_mod_48 hk4).1 he
      have h3dvd : 3 ∣ p := by omega
      have h3eq := (hp.eq_one_or_self_of_dvd 3 h3dvd).resolve_left (by decide)
      omega
    · right; right; right
      have h32 := (two_pow_mod_48 hk4).2 ho
      omega
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k ≤ 1 := by omega
      interval_cases k <;> omega
    right; right; left
    have h16 := four_pow_mod_48 hk2
    omega
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k ≤ 1 := by omega
      interval_cases k <;> omega
    have hpow_ge : 16 ≤ 4 ^ k := by
      calc 16 = 4 ^ 2 := by decide
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk2
    left
    have h16 := four_pow_mod_48 hk2
    omega

theorem not_isSpecialForm_of_mod48 {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (h13 : p % 48 ≠ 13) (h17 : p % 48 ≠ 17) (h19 : p % 48 ≠ 19) (h31 : p % 48 ≠ 31) :
    ¬ Mersenne.Nat.IsSpecialForm p := by
  intro hs
  rcases mod48_of_isSpecialForm hp hp11 hs with h | h | h | h
  · exact h13 h
  · exact h17 h
  · exact h19 h
  · exact h31 h

/-- Shared Cunningham-factor bridge: if `p ≥ 11` is prime, `¬ p.IsSpecialForm`, and there is a
prime `q` with `3 < q < (2^p + 1) / 3` and `(2 : ZMod q) ^ (2 * p) = 1`, then
`NewMersenneConjectureStatement p` holds. -/
theorem nmc_of_not_special_of_cunningham_factor {p q : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hns : ¬ Mersenne.Nat.IsSpecialForm p) (hq : q.Prime) (hq3 : 3 < q)
    (hq_lt : q < (2 ^ p + 1) / 3) (hpow : (2 : ZMod q) ^ (2 * p) = 1) :
    Mersenne.NewMersenneConjectureStatement p := by
  have : Fact q.Prime := ⟨hq⟩
  have hnot_both : ¬ ((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) := by
    rintro ⟨hM, hW⟩
    have hfac : ((2 : ZMod q) ^ p - 1) * ((2 : ZMod q) ^ p + 1) = 0 := by
      have hsq : ((2 : ZMod q) ^ p) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm p 2, hpow]
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with hminus | hplus
    · have hp1 : (2 : ZMod q) ^ p = 1 := sub_eq_zero.mp hminus
      have hcast : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := by
        have h1le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hp1, sub_self]
      have hdvd : q ∣ mersenne p := by
        change q ∣ 2 ^ p - 1
        exact (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mp hcast
      have hpow_ge : 2048 ≤ 2 ^ p := by
        calc 2048 = 2 ^ 11 := by decide
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp11
      have hlt_M : q < mersenne p := by
        change q < 2 ^ p - 1
        omega
      rcases hM.eq_one_or_self_of_dvd q hdvd with h1 | hself
      · omega
      · omega
    · have hp1 : (2 : ZMod q) ^ p = -1 := eq_neg_of_add_eq_zero_left hplus
      have hcast : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hp1, neg_add_cancel]
      have hdvd : q ∣ 2 ^ p + 1 := (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mp hcast
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have h3dvd : 3 ∣ 2 ^ p + 1 := by
        have h := Odd.nat_add_dvd_pow_add_pow (x := 2) (y := 1) hp_odd
        simpa using h
      have hmul : 2 ^ p + 1 = 3 * ((2 ^ p + 1) / 3) := (Nat.mul_div_cancel' h3dvd).symm
      rw [hmul] at hdvd
      have hcop : q.Coprime 3 :=
        hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hq3)
      have hdvdW : q ∣ (2 ^ p + 1) / 3 := hcop.dvd_of_dvd_mul_left hdvd
      rcases hW.2.eq_one_or_self_of_dvd q hdvdW with h1 | hself
      · omega
      · omega
  refine ⟨fun h => absurd h hnot_both, fun h => absurd h.2 hns, fun h => absurd h.2 hns⟩

theorem nmc_three : Mersenne.NewMersenneConjectureStatement 3 := by
  have h1 : (mersenne 3).Prime := by decide
  have h2 : Mersenne.Nat.GivesWagstaffPrime 3 := ⟨by decide, by decide⟩
  have h3 : Mersenne.Nat.IsSpecialForm 3 := ⟨2, Or.inr (Or.inl (by decide))⟩
  exact ⟨fun _ => h3, fun _ => h2, fun _ => h1⟩

theorem nmc_five : Mersenne.NewMersenneConjectureStatement 5 := by
  have h1 : (mersenne 5).Prime := by decide
  have h2 : Mersenne.Nat.GivesWagstaffPrime 5 := ⟨by decide, by decide⟩
  have h3 : Mersenne.Nat.IsSpecialForm 5 := ⟨2, Or.inl (by decide)⟩
  exact ⟨fun _ => h3, fun _ => h2, fun _ => h1⟩

theorem nmc_seven : Mersenne.NewMersenneConjectureStatement 7 := by
  have h1 : (mersenne 7).Prime := by decide
  have h2 : Mersenne.Nat.GivesWagstaffPrime 7 := ⟨by decide, by decide⟩
  have h3 : Mersenne.Nat.IsSpecialForm 7 := ⟨3, Or.inr (Or.inl (by decide))⟩
  exact ⟨fun _ => h3, fun _ => h2, fun _ => h1⟩

theorem main : H1 → H2 → H3 → type_of% @Mersenne.new_mersenne_conjecture := by
  intro h1 h2 h3
  refine Mersenne.new_mersenne_conjecture_of_prime ?_
  intro p hp hodd
  by_cases hp11 : 11 ≤ p
  · by_cases hsg : (2 * p + 1).Prime
    · exact h1 p hp hp11 hsg
    · by_cases hsp : p % 48 = 13 ∨ p % 48 = 17 ∨ p % 48 = 19 ∨ p % 48 = 31
      · rcases hsp with h13 | h17 | h19 | h31
        · exact h3 p hp hp11 hsg (Or.inl h13)
        · exact h3 p hp hp11 hsg (Or.inr (Or.inl h17))
        · exact h3 p hp hp11 hsg (Or.inr (Or.inr (Or.inl h19)))
        · exact h3 p hp hp11 hsg (Or.inr (Or.inr (Or.inr (Or.inl h31))))
      · push Not at hsp
        obtain ⟨h13, h17, h19, h31⟩ := hsp
        by_cases hrec :
            ((6 * p + 1).Prime ∧ ∃ x y : ℕ, 6 * p + 1 = x ^ 2 + 27 * y ^ 2) ∨
            ((8 * p + 1).Prime ∧ ∃ x y : ℕ, 8 * p + 1 = x ^ 2 + 64 * y ^ 2)
        · exact h2 p hp hp11 hsg h13 h17 h19 h31 hrec
        · exact h3 p hp hp11 hsg (Or.inr (Or.inr (Or.inr (Or.inr (not_or.mp hrec)))))
  · have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 := by
      have hp2 := hp.two_le
      interval_cases p
      · exfalso; exact (by decide : ¬ Odd 2) hodd
      · left; rfl
      · exfalso; exact (by decide : ¬ Odd 4) hodd
      · right; left; rfl
      · exfalso; exact (by decide : ¬ Odd 6) hodd
      · right; right; rfl
      · exfalso; exact (by decide : ¬ Odd 8) hodd
      · exfalso; exact (by decide : ¬ Nat.Prime 9) hp
      · exfalso; exact (by decide : ¬ Odd 10) hodd
    rcases hp_cases with rfl | rfl | rfl
    · exact nmc_three
    · exact nmc_five
    · exact nmc_seven

end OMA.R_Mersenne_new_mersenne_conjecture_R4
