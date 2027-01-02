import OMAStatements.S_arxiv_2206_00958_c2
import Mathlib

namespace Pf220600958
open OMA.S_arxiv_2206_00958_c2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

lemma two0 : (2 : K) = 0 := CharTwo.two_eq_zero

lemma frob (k : ℕ) (x y : K) : (x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k := add_pow_char_pow x y 2 k

lemma D_eq (k : ℕ) (x a : K) :
    (x + a) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = x ^ 2 ^ k * a + a ^ 2 ^ k * x + a ^ 2 ^ k * a := by
  rw [pow_succ, pow_succ, frob]
  linear_combination (x ^ 2 ^ k * x) * (two0 (K := K))

lemma eq_of_add_eq_zero {x y : K} (h : x + y = 0) : x = y := by
  have := eq_neg_of_add_eq_zero_left h
  rwa [CharTwo.neg_eq] at this

lemma unit_pow {n m : ℕ} (hK : Fintype.card K = 2 ^ n) {s : K} (hs : s ≠ 0)
    (h : s ^ m = 1) : s ^ Nat.gcd m (2 ^ n - 1) = 1 := by
  have h2 : s ^ (2 ^ n - 1) = 1 := by rw [← hK]; exact FiniteField.pow_card_sub_one_eq_one s hs
  exact pow_gcd_eq_one.2 ⟨h, h2⟩

lemma apn_of (n k : ℕ) (hK : Fintype.card K = 2 ^ n) (hk : 0 < k) (hc : Nat.Coprime k n) :
    IsAPN (fun x : K => x ^ (2 ^ k + 1)) := by
  intro a b ha
  have key : ∀ x y : K, x ≠ y → (x + a) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) =
      (y + a) ^ (2 ^ k + 1) + y ^ (2 ^ k + 1) → x + y = a := by
    intro x y hxy h
    rw [D_eq, D_eq] at h
    set t := x + y with ht
    have ht0 : t ≠ 0 := fun h0 => hxy (eq_of_add_eq_zero h0)
    have hL : t ^ 2 ^ k * a = a ^ 2 ^ k * t := by
      have := frob k x y
      linear_combination h + this * a + (y ^ 2 ^ k * a - x * a ^ 2 ^ k) * (two0 (K := K))
    set s := t / a with hs
    have hs0 : s ≠ 0 := div_ne_zero ht0 ha
    have hq : s ^ (2 ^ k - 1) = 1 := by
      have h1 : s ^ 2 ^ k = s := by
        rw [hs, div_pow, div_eq_div_iff (pow_ne_zero _ ha) ha]
        linear_combination hL
      have e : s ^ 2 ^ k = s ^ (2 ^ k - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [e] at h1
      exact mul_right_cancel₀ hs0 (by rw [h1, one_mul])
    have := unit_pow hK hs0 hq
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hc, pow_one, pow_one] at this
    rw [hs, div_eq_one_iff_eq ha] at this
    exact this
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have e1 := key x y hxy (hx.trans hy.symm)
  have e2 := key x z hxz (hx.trans hz.symm)
  exact hyz (add_left_cancel (e1.trans e2.symm))

lemma not_apn (n k : ℕ) (hK : Fintype.card K = 2 ^ n) (hk : 0 < k) (hc : ¬ Nat.Coprime k n) :
    ¬ IsAPN (fun x : K => x ^ (2 ^ k + 1)) := by
  intro hA
  set g := Nat.gcd k n
  have hg : 2 ≤ g := by
    have : g ≠ 1 := hc
    have : 0 < g := Nat.gcd_pos_of_pos_left _ hk
    omega
  have h4 : 4 ≤ 2 ^ g := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show 2 ^ g - 1 ≠ 1 by omega)
  have hgd := Nat.pow_sub_one_gcd_pow_sub_one 2 k n
  have hpk : p ∣ 2 ^ k - 1 := hpd.trans (hgd ▸ Nat.gcd_dvd_left _ _)
  have hpn : p ∣ 2 ^ n - 1 := hpd.trans (hgd ▸ Nat.gcd_dvd_right _ _)
  haveI := Fact.mk hp
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Kˣ) p (by rw [Fintype.card_units, hK]; exact hpn)
  have hu1 : (u : K) ^ (2 ^ k - 1) = 1 := by
    have := orderOf_dvd_iff_pow_eq_one.1 (hu ▸ hpk)
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have huq : (u : K) ^ 2 ^ k = u := by
    rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := k)), pow_succ, hu1, one_mul]
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  have hne1 : (u : K) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    exact hp.one_lt.ne hu
  have hA1 : (Finset.univ.filter (fun x : K => (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = 1)).card ≤ 2 :=
    hA 1 1 one_ne_zero
  have hsub : ({0, 1, (u : K)} : Finset K) ⊆
      Finset.univ.filter (fun x : K => (x + 1) ^ (2 ^ k + 1) + x ^ (2 ^ k + 1) = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D_eq, one_pow, mul_one, one_mul]
    rcases hx with rfl | rfl | rfl
    · simp
    · linear_combination two0 (K := K)
    · rw [huq]; linear_combination (u : K) * two0 (K := K)
  have h3 : ({0, 1, (u : K)} : Finset K).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne1.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨zero_ne_one, hu0.symm⟩
  have := Finset.card_le_card hsub
  omega

lemma bij_iff (n k : ℕ) (hK : Fintype.card K = 2 ^ n) (hk : 0 < k) (hc : Nat.Coprime k n) :
    Function.Bijective (fun x : K => x ^ (2 ^ k + 1)) ↔ Odd n := by
  rw [← Finite.injective_iff_bijective]
  rcases Nat.even_or_odd n with he | ho
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.2 he
    simp only [hno, iff_false]
    intro hinj
    have hko : Odd k := by
      rcases Nat.even_or_odd k with hke | hko
      · exfalso
        have : 2 ∣ Nat.gcd k n := Nat.dvd_gcd hke.two_dvd he.two_dvd
        rw [hc] at this
        omega
      · exact hko
    obtain ⟨m, hm⟩ := he
    have h3n : 3 ∣ 2 ^ n - 1 := by
      have := Nat.sub_dvd_pow_sub_pow 4 1 m
      rw [one_pow] at this
      rw [hm, ← two_mul, pow_mul]
      simpa using this
    have h3k : 3 ∣ 2 ^ k + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow 2 1 hko
      simpa using this
    haveI := Fact.mk Nat.prime_three
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card (G := Kˣ) 3 (by rw [Fintype.card_units, hK]; exact h3n)
    have hw1 : (w : K) ^ (2 ^ k + 1) = 1 := by
      have := orderOf_dvd_iff_pow_eq_one.1 (hw ▸ h3k)
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    have hwne : (w : K) ≠ 1 := by
      intro h
      have : w = 1 := Units.ext h
      rw [this, orderOf_one] at hw
      omega
    apply hwne
    apply hinj
    simp only
    rw [hw1, one_pow]
  · simp only [ho, iff_true]
    intro x y hxy
    simp only at hxy
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by positivity)] at hxy
      exact (pow_eq_zero_iff (by positivity)).1 hxy.symm |>.symm
    have hy : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (by positivity)] at hxy
      exact hx ((pow_eq_zero_iff (by positivity)).1 hxy)
    set u := y / x with hu
    have hu0 : u ≠ 0 := div_ne_zero hy hx
    have hu1 : u ^ (2 ^ k + 1) = 1 := by
      rw [hu, div_pow, ← hxy, div_self (pow_ne_zero _ hx)]
    have e : 2 ^ (2 * k) - 1 = (2 ^ k + 1) * (2 ^ k - 1) := by
      have h1 := Nat.one_le_two_pow (n := k)
      have h2 := Nat.one_le_two_pow (n := 2 * k)
      zify [h1, h2]
      ring
    have hu2 : u ^ (2 ^ (2 * k) - 1) = 1 := by rw [e, pow_mul, hu1, one_pow]
    have := unit_pow hK hu0 hu2
    have hc2 : Nat.Coprime (2 * k) n :=
      Nat.Coprime.mul (Nat.coprime_two_left.2 ho) hc
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hc2, pow_one, pow_one, hu, div_eq_one_iff_eq hx] at this
    exact this.symm

end Pf220600958

open Pf220600958 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958_c2.main := by
  intro K _ _ _ _ n k hK hk
  refine ⟨⟨fun h => ?_, apn_of n k hK hk⟩, bij_iff n k hK hk⟩
  by_contra hc
  exact not_apn n k hK hk hc h
