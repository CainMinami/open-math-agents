import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib
open scoped BigOperators

/-!
Step `Erdos1052.erdos_1052.R2.H2.R6.H1.R3.H1.R2.H1.R1.H2.R1.H1.R1.H1`.
If `3` divides `A = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)` for odd powerful
`c ≤ 150`, then `3 | 1 + p^e` for some `p^e | c`; this forces `p = 5` and `e = 3`, so
`c = 125` and `A = 126`, divisible by `9`.  The product equation then has `3`-adic
valuation at least `2` on the left but at most `1` on the right (`∏ p ∈ S, p` contains `3`
at most once).  So for `c = 125` no `(a, S)` exists and `K = 0` works.
-/

namespace AuxYellow

open Finset

lemma fac_ge_of_dvd {m r e : ℕ} (hr : r.Prime) (hm : m ≠ 0) (hd : r^e ∣ m) :
    e ≤ m.factorization r := by
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero e hr.ne_zero) hm).mpr hd
  have := hle r
  simpa [Nat.factorization_pow, hr.factorization_self] using this

lemma two_pow_mod3 : ∀ e : ℕ, 2^e % 3 = if e % 2 = 0 then 1 else 2 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have h1 : (e+1)%2 = 1 := by omega
      simp [h, h1]
    · have h1 : (e+1)%2 = 0 := by omega
      simp [h, h1]

lemma fac_prod_primes {S : Finset ℕ} {r : ℕ} (hr : r.Prime) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun x hx => (hS x hx).ne_zero)]
  have h1 : ∀ p ∈ S, p.factorization r = if p = r then 1 else 0 := by
    intro p hp
    by_cases hpr : p = r
    · subst hpr; rw [if_pos rfl]; exact (hS p hp).factorization_self
    · rw [if_neg hpr]
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hd).symm)
  rw [Finset.sum_congr rfl h1]
  by_cases hmem : r ∈ S
  · rw [if_pos hmem, Finset.sum_eq_single r]
    · simp
    · intro p hp hpr; simp [hpr]
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg hmem]
    apply Finset.sum_eq_zero
    intro p hp
    have : p ≠ r := fun e => hmem (e ▸ hp)
    simp [this]

/-- The only odd powerful `c ≤ 150` with `3` dividing the fixed product is `c = 125`. -/
theorem only125 (c : ℕ) (hle : c ≤ 150) (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (h3 : 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) : c = 125 := by
  obtain ⟨k, hk⟩ := hodd
  have hcpos : 0 < c := by omega
  have hc0 : c ≠ 0 := by omega
  have h3p : (3:ℕ).Prime := by norm_num
  obtain ⟨p, hpP, hp3d⟩ :=
    (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp h3p) (fun q : ℕ => 1 + q ^ c.factorization q)).mp h3
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpP
  have hpc : p ∣ c := Nat.dvd_of_mem_primeFactors hpP
  have he2 : 2 ≤ c.factorization p := hpow p hpP
  have hpdiv : p ^ c.factorization p ∣ c := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hc0]
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q ^ c.factorization q) hpP
  have hpe_le : p ^ c.factorization p ≤ c := Nat.le_of_dvd hcpos hpdiv
  have hp_not2 : p ≠ 2 := by
    intro e; subst e; omega
  -- p^e ≡ 2 (mod 3)
  have hpe2 : p ^ c.factorization p % 3 = 2 := by
    have hmod0 : (1 + p ^ c.factorization p) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hp3d
    have hlt3 := Nat.mod_lt (p ^ c.factorization p) (show 0 < 3 by decide)
    interval_cases h : p ^ c.factorization p % 3
    · rw [Nat.add_mod, h] at hmod0; omega
    · rw [Nat.add_mod, h] at hmod0; omega
    · rfl
  have hpmod : p % 3 = 2 := by
    have hlt3 : p % 3 < 3 := Nat.mod_lt _ (by decide)
    have hpmodpow : (p % 3) ^ c.factorization p % 3 = 2 := by
      rw [← Nat.pow_mod]; exact hpe2
    interval_cases h : p % 3
    · have hpos : 0 < c.factorization p := by omega
      rw [zero_pow hpos.ne'] at hpmodpow
      omega
    · rw [one_pow] at hpmodpow; omega
    · rfl
  have heodd : c.factorization p % 2 = 1 := by
    have h2 := two_pow_mod3 (c.factorization p)
    have hpw : p ^ c.factorization p % 3 = 2 ^ c.factorization p % 3 := by
      rw [Nat.pow_mod, hpmod]
    rw [hpw, h2] at hpe2
    by_contra hcon
    have h0 : c.factorization p % 2 = 0 := by omega
    rw [if_pos h0] at hpe2
    norm_num at hpe2
  have he3 : 3 ≤ c.factorization p := by omega
  have hp5 : 5 ≤ p := by
    have := hpprime.two_le; omega
  have hp_eq : p = 5 := by
    by_contra hne
    have h6 : 6 ≤ p := by omega
    have h63 : (6:ℕ)^3 ≤ p^3 := Nat.pow_le_pow_left h6 3
    have h3le : p^3 ≤ p^c.factorization p := Nat.pow_le_pow_right hpprime.pos he3
    norm_num at h63
    omega
  subst hp_eq
  have he_eq : c.factorization 5 = 3 := by
    by_contra hne
    have h5 : 5 ≤ c.factorization 5 := by omega
    have h55 : (5:ℕ)^5 ≤ 5^c.factorization 5 := Nat.pow_le_pow_right (by norm_num) h5
    have hle150 : 5^c.factorization 5 ≤ c := hpe_le
    norm_num at h55
    omega
  have h125 : (125:ℕ) ∣ c := by
    rw [show (125:ℕ) = 5^3 by norm_num, ← he_eq]
    exact hpdiv
  obtain ⟨t, ht⟩ := h125
  have ht1 : t = 1 := by
    have hpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · rw [mul_zero] at ht; omega
      · exact h
    have hle150 : 125 * t ≤ 150 := by omega
    omega
  rw [ht1, mul_one] at ht
  exact ht

/-- For `c = 125` the product equation is impossible (3-adic valuation). -/
theorem eq_contra (a : ℕ) (ha : 5 ≤ a) (S : Finset ℕ)
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 125)
    (heq : ((2 ^ a + 1) * ∏ q ∈ (125:ℕ).primeFactors, (1 + q ^ (125:ℕ).factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * 125) * ∏ p ∈ S, p) : False := by
  have hpf : (125:ℕ).primeFactors = {5} := by
    rw [show (125:ℕ) = 5^3 by norm_num]
    exact Nat.primeFactors_prime_pow (by decide) (by norm_num)
  have hAf : (∏ q ∈ (125:ℕ).primeFactors, (1 + q ^ (125:ℕ).factorization q)) = 126 := by
    rw [hpf, Finset.prod_singleton]
    have hf : (125:ℕ).factorization 5 = 3 := by
      rw [show (125:ℕ) = 5^3 by norm_num]
      exact Nat.factorization_pow_self (by norm_num : (5:ℕ).Prime)
    rw [hf]; norm_num
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (hSprime p hp).1
  have hA0 : (∏ q ∈ (125:ℕ).primeFactors, (1 + q ^ (125:ℕ).factorization q)) ≠ 0 := by
    rw [hAf]; norm_num
  have hP10 : (∏ p ∈ S, (1+p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => by
    have := (hS p hp).pos; positivity)
  have hP20 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have h1 : (2:ℕ)^a + 1 ≠ 0 := by positivity
  have hpow : (2:ℕ)^(a+1) ≠ 0 := by positivity
  have h125n : (125:ℕ) ≠ 0 := by norm_num
  have hrhs : 2 * (2^a * 125) = 2^(a+1) * 125 := by ring
  rw [hrhs] at heq
  have h := congrArg (fun n : ℕ => n.factorization 3) heq
  rw [Nat.factorization_mul (mul_ne_zero h1 hA0) hP10, Nat.factorization_mul h1 hA0,
      Nat.factorization_mul (mul_ne_zero hpow h125n) hP20,
      Nat.factorization_mul hpow h125n] at h
  simp only [Finsupp.add_apply] at h
  rw [Nat.factorization_prod_apply (g := fun p => 1 + p) (S := S)
        (fun x hx => by have := (hS x hx).pos; positivity),
      Nat.factorization_prod_apply (g := fun p => p) (S := S)
        (fun x hx => (hS x hx).ne_zero)] at h
  have hP2 : ∑ x ∈ S, x.factorization 3 = if (3:ℕ) ∈ S then 1 else 0 := by
    rw [← Nat.factorization_prod_apply (g := fun p => p) (S := S) (fun x hx => (hS x hx).ne_zero)]
    exact fac_prod_primes (by norm_num : (3:ℕ).Prime) hS
  have h2v : ((2:ℕ)^(a+1)).factorization 3 = 0 := by
    rw [Nat.factorization_pow]
    have h2 : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [h2]
  have h125v : (125:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [hP2, h2v, h125v] at h
  simp only [zero_add, zero_add] at h
  have hA3 : 2 ≤ (∏ q ∈ (125:ℕ).primeFactors, (1 + q ^ (125:ℕ).factorization q)).factorization 3 := by
    rw [hAf]
    exact fac_ge_of_dvd (by norm_num : (3:ℕ).Prime) (by norm_num) (by norm_num : (3:ℕ)^2 ∣ 126)
  by_cases hm : (3:ℕ) ∈ S
  · rw [if_pos hm] at h
    have hsume : 0 ≤ ∑ p ∈ S, (1+p).factorization 3 := Finset.sum_nonneg (fun q _ => Nat.zero_le _)
    omega
  · rw [if_neg hm] at h
    have hsume : 0 ≤ ∑ p ∈ S, (1+p).factorization 3 := Finset.sum_nonneg (fun q _ => Nat.zero_le _)
    omega

end AuxYellow

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro c hle hodd hpow h3 hsum
  have hc : c = 125 := AuxYellow.only125 c hle hodd hpow h3
  subst hc
  refine ⟨0, ?_⟩
  intro a S ha hS4 hSprime heq T hTS hpair
  exact (AuxYellow.eq_contra a ha S hSprime heq).elim
