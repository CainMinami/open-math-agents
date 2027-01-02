import FormalConjectures.Wikipedia.EulerSumOfPowers
import Mathlib

/-
Reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R3 of Euler's sum of powers
conjecture for `k ≥ 6`.

Unconditionally proved inside `main`:
1. Primitive (GCD-1) reduction by strong induction on `b`: every counterexample reduces to a
   primitive one where no prime `p` divides `b` and all `a i`.
2. Strict term bounds: `∀ i, a i < b` and `2 ≤ b` (since `1 < n` and all `a i > 0`).
3. Universal Fermat-prime unique-coprime-summand obstruction: for every prime `p` with
   `(p - 1) ∣ k` and `n < p`, we must have `¬ p ∣ b` and
   `(Finset.univ.filter (fun i : Fin n => ¬ p ∣ a i)).card = 1` (all but one summand divisible by `p`).
4. Mod-8 even-exponent obstruction: when `Even k` and `n < 8`, `¬ 2 ∣ b` and exactly one `a i`
   is odd.
5. Mod-9 (`6 ∣ k`) obstruction: when `6 ∣ k` and `n < 9`, `¬ 3 ∣ b` and exactly one `a i` is
   coprime to `3`.

Zero-overstrengthening split of the reduced counterexample core (`1 < n`, `5 < k`, `n < k`):
* `H1`: Fermat-Euler two-term theorem (`n = 2 ∧ (3 ∣ k ∨ 4 ∣ k)`), covering all exponents
  divisible by `3` or `4` (via Mathlib's `fermatLastTheoremThree` and `fermatLastTheoremFour`).
* `H2`: Uniform-summand collapse (`∀ i1 i2, a i1 = a i2`), i.e., `n * c ^ k = b ^ k`, forcing
  `k < 2 ^ k ≤ n`.
* `H3`: Open core (literal specialization of `eulers_sum_of_powers_conjecture` with `n < k`).
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R3

open Finset

/-- Fermat-Euler two-term theorem: no positive integers satisfy `a 0 ^ k + a 1 ^ k = b ^ k`
when `5 < k` and `3 ∣ k ∨ 4 ∣ k`. -/
def H1 : Prop :=
  ∀ (k b : ℕ) (a : Fin 2 → ℕ),
    5 < k → (3 ∣ k ∨ 4 ∣ k) → (∀ i, 0 < a i) →
    ∑ i, (a i) ^ k ≠ b ^ k

/-- Uniform-summand collapse: if all `a i` are equal (`n * c ^ k = b ^ k`), then `k ≤ n`
(contradicting `n < k`). -/
def H2 : Prop :=
  ∀ (n k b : ℕ) (a : Fin n → ℕ),
    1 < n → 5 < k → n < k → (∀ i, 0 < a i) → (∀ i1 i2, a i1 = a i2) →
    ∑ i, (a i) ^ k ≠ b ^ k

/-- Open core of Euler's sum of powers conjecture (`1 < n`, `5 < k`, `n < k`, `2 ≤ b`,
`∀ i, 0 < a i ∧ a i < b`, primitive, universal Fermat-prime, mod-8, and mod-9
unique-coprime-summand obstructions, outside `H1` and `H2`). -/
def H3 : Prop :=
  ∀ (n k b : ℕ) (a : Fin n → ℕ),
    1 < n → 5 < k → n < k → 2 ≤ b →
    (∀ i, 0 < a i ∧ a i < b) →
    (∀ p : ℕ, p.Prime → ¬ (p ∣ b ∧ ∀ i, p ∣ a i)) →
    (∀ p : ℕ, p.Prime → (p - 1) ∣ k → n < p →
      ¬ p ∣ b ∧ (Finset.univ.filter (fun i : Fin n => ¬ p ∣ a i)).card = 1) →
    (Even k → n < 8 →
      ¬ 2 ∣ b ∧ (Finset.univ.filter (fun i : Fin n => ¬ 2 ∣ a i)).card = 1) →
    (6 ∣ k → n < 9 →
      ¬ 3 ∣ b ∧ (Finset.univ.filter (fun i : Fin n => ¬ 3 ∣ a i)).card = 1) →
    ¬ (n = 2 ∧ (3 ∣ k ∨ 4 ∣ k)) →
    ¬ (∀ i1 i2, a i1 = a i2) →
    ∑ i, (a i) ^ k ≠ b ^ k

lemma strict_term_bounds {n k b : ℕ} (hn : 1 < n) (hk : 0 < k) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, (a i) ^ k = b ^ k) :
    2 ≤ b ∧ ∀ i, a i < b := by
  have hlt : ∀ i : Fin n, a i < b := by
    intro i
    have hex : ∃ j : Fin n, j ≠ i := by
      by_cases hi : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
    obtain ⟨j, hji⟩ := hex
    have hsplit : (a i) ^ k + (a j) ^ k ≤ ∑ t : Fin n, (a t) ^ k := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset (f := fun t : Fin n => (a t) ^ k) hsub
      rw [Finset.sum_pair hji.symm] at h1
      exact h1
    have hj_pos : 0 < (a j) ^ k := Nat.pow_pos (ha j)
    have hpow_lt : (a i) ^ k < b ^ k := by omega
    by_contra hge
    have hle : b ≤ a i := by omega
    have := Nat.pow_le_pow_left hle k
    omega
  have hb2 : 2 ≤ b := by
    have i0 : Fin n := ⟨0, by omega⟩
    have := ha i0
    have := hlt i0
    omega
  exact ⟨hb2, hlt⟩

lemma exists_primitive_euler {n k b : ℕ} (hn : 1 < n) (hk : 0 < k) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, (a i) ^ k = b ^ k) :
    ∃ (b' : ℕ) (a' : Fin n → ℕ),
      (∀ i, 0 < a' i) ∧ (∑ i, (a' i) ^ k = b' ^ k) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ b' ∧ ∀ i, p ∣ a' i)) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hprim : ∀ p : ℕ, p.Prime → ¬ (p ∣ b ∧ ∀ i, p ∣ a i)
    · exact ⟨b, a, ha, hsum, hprim⟩
    · have hex : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ∀ i, p ∣ a i := by
        by_contra hnone
        apply hprim
        intro p hp hdiv
        exact hnone ⟨p, hp, hdiv.1, hdiv.2⟩
      obtain ⟨p, hp, hpb, hpa⟩ := hex
      let b1 : ℕ := b / p
      let a1 : Fin n → ℕ := fun i => a i / p
      have hb1_mul : p * b1 = b := Nat.mul_div_cancel' hpb
      have ha1_mul : ∀ i, p * a1 i = a i := fun i => Nat.mul_div_cancel' (hpa i)
      have ha1_pos : ∀ i, 0 < a1 i := by
        intro i
        by_contra h0
        have hze : a1 i = 0 := by omega
        have hm := ha1_mul i
        rw [hze, mul_zero] at hm
        have := ha i
        omega
      have hsum1 : ∑ i, (a1 i) ^ k = b1 ^ k := by
        have hmul : p ^ k * ∑ i, (a1 i) ^ k = p ^ k * b1 ^ k := by
          rw [Finset.mul_sum, ← mul_pow, hb1_mul]
          have hL : ∑ i, p ^ k * (a1 i) ^ k = ∑ i, (a i) ^ k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_pow, ha1_mul i]
          rw [hL, hsum]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul
      have hb_pos : 0 < b := by
        have := (strict_term_bounds hn hk a ha hsum).1
        omega
      have hb1_lt : b1 < b := Nat.div_lt_self hb_pos hp.one_lt
      exact ih b1 hb1_lt a1 ha1_pos hsum1

lemma pow_mod_prime_euler {p k x : ℕ} (hp : p.Prime) (hk : 0 < k) (hpk : (p - 1) ∣ k) :
    (x ^ k : ZMod p) = if p ∣ x then 0 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpx : p ∣ x
  · rw [if_pos hpx]
    have hx0 : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr hpx
    rw [hx0, zero_pow hk.ne']
  · rw [if_neg hpx]
    have hx0 : (x : ZMod p) ≠ 0 := fun h => hpx ((ZMod.natCast_eq_zero_iff x p).mp h)
    obtain ⟨t, rfl⟩ := hpk
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]

lemma fermat_prime_obstruction {n k b p : ℕ} (hk : 0 < k) (hp : p.Prime) (hpk : (p - 1) ∣ k)
    (hnp : n < p) (a : Fin n → ℕ) (hsum : ∑ i, (a i) ^ k = b ^ k)
    (hprim : ∀ q : ℕ, q.Prime → ¬ (q ∣ b ∧ ∀ i, q ∣ a i)) :
    ¬ p ∣ b ∧ (Finset.univ.filter (fun i : Fin n => ¬ p ∣ a i)).card = 1 := by
  let c := (Finset.univ.filter (fun i : Fin n => ¬ p ∣ a i)).card
  have hc_lt : c < p := by
    have : c ≤ n := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ¬ p ∣ a i)
      simpa using this
    omega
  have hL : ((∑ i, (a i) ^ k : ℕ) : ZMod p) = (c : ZMod p) := by
    rw [Nat.cast_sum]
    have hterm : ∑ i : Fin n, (((a i) ^ k : ℕ) : ZMod p) =
        ∑ i : Fin n, if ¬ p ∣ a i then (1 : ZMod p) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, pow_mod_prime_euler hp hk hpk]
      by_cases h : p ∣ a i <;> simp [h]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  by_cases hpb : p ∣ b
  · exfalso
    have hR : ((b ^ k : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_pow, pow_mod_prime_euler hp hk hpk, if_pos hpb]
    have hz : (c : ZMod p) = 0 := by rw [← hL, hsum, hR]
    have hd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp hz
    have hc0 : c = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hall : ∀ i : Fin n, p ∣ a i := by
      intro i
      by_contra hnd
      have hpos : 0 < c := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩⟩
      omega
    exact hprim p hp ⟨hpb, hall⟩
  · refine ⟨hpb, ?_⟩
    have hR : ((b ^ k : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_pow, pow_mod_prime_euler hp hk hpk, if_neg hpb]
    have hz : (c : ZMod p) = (1 : ℕ) := by rw [← hL, hsum, hR, Nat.cast_one]
    have hmod : c % p = 1 % p := (ZMod.natCast_eq_natCast_iff' c 1 p).mp hz
    have h1lt : 1 < p := hp.one_lt
    rw [Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt h1lt] at hmod
    exact hmod

lemma pow_mod_eight_euler {k x : ℕ} (hk4 : 4 ≤ k) (heven : Even k) :
    (x ^ k : ZMod 8) = if 2 ∣ x then 0 else 1 := by
  by_cases h2 : 2 ∣ x
  · rw [if_pos h2]
    have h8 : 8 ∣ x ^ k := by
      calc 8 ∣ 2 ^ 4 := by decide
        _ ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk4
        _ ∣ x ^ k := pow_dvd_pow_of_dvd h2 k
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x ^ k) 8).mpr h8
  · rw [if_neg h2]
    obtain ⟨t, rfl⟩ := heven
    have hsq : (x : ZMod 8) ^ 2 = 1 := by
      have hmod : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      have hcast : ((x ^ 2 : ℕ) : ZMod 8) = ((1 : ℕ) : ZMod 8) := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.pow_mod]
        rcases hmod with h | h | h | h <;> simp [h]
      simpa using hcast
    rw [← two_mul, pow_mul, hsq, one_pow]

lemma mod_eight_obstruction {n k b : ℕ} (hk4 : 4 ≤ k) (heven : Even k) (hn8 : n < 8)
    (a : Fin n → ℕ) (hsum : ∑ i, (a i) ^ k = b ^ k)
    (hprim : ∀ q : ℕ, q.Prime → ¬ (q ∣ b ∧ ∀ i, q ∣ a i)) :
    ¬ 2 ∣ b ∧ (Finset.univ.filter (fun i : Fin n => ¬ 2 ∣ a i)).card = 1 := by
  let c := (Finset.univ.filter (fun i : Fin n => ¬ 2 ∣ a i)).card
  have hc_lt : c < 8 := by
    have : c ≤ n :=
      le_trans (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ¬ 2 ∣ a i)) (by simp)
    omega
  have hL : ((∑ i, (a i) ^ k : ℕ) : ZMod 8) = (c : ZMod 8) := by
    rw [Nat.cast_sum]
    have hterm : ∑ i : Fin n, (((a i) ^ k : ℕ) : ZMod 8) =
        ∑ i : Fin n, if ¬ 2 ∣ a i then (1 : ZMod 8) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, pow_mod_eight_euler hk4 heven]
      by_cases h : 2 ∣ a i <;> simp [h]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  by_cases h2b : 2 ∣ b
  · exfalso
    have hR : ((b ^ k : ℕ) : ZMod 8) = 0 := by
      rw [Nat.cast_pow, pow_mod_eight_euler hk4 heven, if_pos h2b]
    have hz : (c : ZMod 8) = 0 := by rw [← hL, hsum, hR]
    have hd : 8 ∣ c := (ZMod.natCast_eq_zero_iff c 8).mp hz
    have hc0 : c = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hall : ∀ i : Fin n, 2 ∣ a i := by
      intro i
      by_contra hnd
      have hpos : 0 < c := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩⟩
      omega
    exact hprim 2 Nat.prime_two ⟨h2b, hall⟩
  · refine ⟨h2b, ?_⟩
    have hR : ((b ^ k : ℕ) : ZMod 8) = 1 := by
      rw [Nat.cast_pow, pow_mod_eight_euler hk4 heven, if_neg h2b]
    have hz : (c : ZMod 8) = (1 : ℕ) := by rw [← hL, hsum, hR, Nat.cast_one]
    have hmod : c % 8 = 1 % 8 := (ZMod.natCast_eq_natCast_iff' c 1 8).mp hz
    rw [Nat.mod_eq_of_lt hc_lt] at hmod
    omega

lemma pow_mod_nine_euler {k x : ℕ} (hk6 : 6 ∣ k) (hk_pos : 0 < k) :
    (x ^ k : ZMod 9) = if 3 ∣ x then 0 else 1 := by
  by_cases h3 : 3 ∣ x
  · rw [if_pos h3]
    have hk2 : 2 ≤ k := by
      obtain ⟨t, rfl⟩ := hk6
      have : 1 ≤ t := by omega
      omega
    have h9 : 9 ∣ x ^ k := by
      calc 9 ∣ 3 ^ 2 := by decide
        _ ∣ 3 ^ k := Nat.pow_dvd_pow 3 hk2
        _ ∣ x ^ k := pow_dvd_pow_of_dvd h3 k
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x ^ k) 9).mpr h9
  · rw [if_neg h3]
    obtain ⟨t, rfl⟩ := hk6
    have h6 : (x : ZMod 9) ^ 6 = 1 := by
      have hmod : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by
        omega
      have hcast : ((x ^ 6 : ℕ) : ZMod 9) = ((1 : ℕ) : ZMod 9) := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.pow_mod]
        rcases hmod with h | h | h | h | h | h <;> simp [h]
      simpa using hcast
    rw [pow_mul, h6, one_pow]

lemma mod_nine_obstruction {n k b : ℕ} (hk_pos : 0 < k) (hk6 : 6 ∣ k) (hn9 : n < 9)
    (a : Fin n → ℕ) (hsum : ∑ i, (a i) ^ k = b ^ k)
    (hprim : ∀ q : ℕ, q.Prime → ¬ (q ∣ b ∧ ∀ i, q ∣ a i)) :
    ¬ 3 ∣ b ∧ (Finset.univ.filter (fun i : Fin n => ¬ 3 ∣ a i)).card = 1 := by
  let c := (Finset.univ.filter (fun i : Fin n => ¬ 3 ∣ a i)).card
  have hc_lt : c < 9 := by
    have : c ≤ n := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ¬ 3 ∣ a i)
      simpa using this
    omega
  have hL : ((∑ i, (a i) ^ k : ℕ) : ZMod 9) = (c : ZMod 9) := by
    rw [Nat.cast_sum]
    have hterm : ∑ i : Fin n, (((a i) ^ k : ℕ) : ZMod 9) =
        ∑ i : Fin n, if ¬ 3 ∣ a i then (1 : ZMod 9) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, pow_mod_nine_euler hk6 hk_pos]
      by_cases h : 3 ∣ a i <;> simp [h]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  by_cases h3b : 3 ∣ b
  · exfalso
    have hR : ((b ^ k : ℕ) : ZMod 9) = 0 := by
      rw [Nat.cast_pow, pow_mod_nine_euler hk6 hk_pos, if_pos h3b]
    have hz : (c : ZMod 9) = 0 := by rw [← hL, hsum, hR]
    have hd : 9 ∣ c := (ZMod.natCast_eq_zero_iff c 9).mp hz
    have hc0 : c = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hall : ∀ i : Fin n, 3 ∣ a i := by
      intro i
      by_contra hnd
      have hpos : 0 < c := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩⟩
      omega
    exact hprim 3 Nat.prime_three ⟨h3b, hall⟩
  · refine ⟨h3b, ?_⟩
    have hR : ((b ^ k : ℕ) : ZMod 9) = 1 := by
      rw [Nat.cast_pow, pow_mod_nine_euler hk6 hk_pos, if_neg h3b]
    have hz : (c : ZMod 9) = (1 : ℕ) := by rw [← hL, hsum, hR, Nat.cast_one]
    have hmod : c % 9 = 1 % 9 := (ZMod.natCast_eq_natCast_iff' c 1 9).mp hz
    rw [Nat.mod_eq_of_lt hc_lt] at hmod
    omega

theorem main : H1 → H2 → H3 → type_of% @EulerSumOfPowers.eulers_sum_of_powers_conjecture := by
  intro h1 h2 h3 n k b hn hk a ha hsum
  by_contra hlt
  have hnk : n < k := by omega
  obtain ⟨b', a', ha', hsum', hprim⟩ := exists_primitive_euler hn (by omega) a ha hsum
  obtain ⟨hb2, ha_lt⟩ := strict_term_bounds hn (by omega) a' ha' hsum'
  by_cases h1c : n = 2 ∧ (3 ∣ k ∨ 4 ∣ k)
  · rcases h1c with ⟨rfl, hd⟩
    exact h1 k b' a' hk hd ha' hsum'
  · by_cases h2c : ∀ i1 i2, a' i1 = a' i2
    · exact h2 n k b' a' hn hk hnk ha' h2c hsum'
    · have hfp : ∀ p : ℕ, p.Prime → (p - 1) ∣ k → n < p →
          ¬ p ∣ b' ∧ (Finset.univ.filter (fun i : Fin n => ¬ p ∣ a' i)).card = 1 :=
        fun p hp hpk hnp => fermat_prime_obstruction (by omega) hp hpk hnp a' hsum' hprim
      have h8 : Even k → n < 8 →
          ¬ 2 ∣ b' ∧ (Finset.univ.filter (fun i : Fin n => ¬ 2 ∣ a' i)).card = 1 :=
        fun he hn8 => mod_eight_obstruction (by omega) he hn8 a' hsum' hprim
      have h9 : 6 ∣ k → n < 9 →
          ¬ 3 ∣ b' ∧ (Finset.univ.filter (fun i : Fin n => ¬ 3 ∣ a' i)).card = 1 :=
        fun h6 hn9 => mod_nine_obstruction (by omega) h6 hn9 a' hsum' hprim
      exact h3 n k b' a' hn hk hnk hb2 (fun i => ⟨ha' i, ha_lt i⟩) hprim hfp h8 h9 h1c h2c hsum'

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R3
