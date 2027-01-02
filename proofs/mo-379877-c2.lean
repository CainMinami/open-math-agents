import OMAStatements.S_mo_379877_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-379877-c2.lean (declaration OMA.S_mo_379877_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof. p / q is a root of q X - p, whose coefficients q and -p are allowed. Rational root
-- theorem (Mathlib's `den_dvd_of_is_root`, transported from ℂ to ℚ): if m / n in lowest terms is a
-- root of an integer polynomial f, then n divides the leading coefficient of f; for f ≠ 0 with
-- allowed coefficients this is ± a prime. Hence 4/9 = (2/3)(2/3) and 16/15 = 2/3 + 2/5 are not in
-- the set, since neither 9 nor 15 divides a prime. (The rational-root route follows the review
-- issue #382612 and the report #381538, whose example is 4/9.)

open Polynomial

namespace W62mo379877

open OMA.S_mo_379877_c2

theorem allowed_prime {p : ℕ} (hp : p.Prime) : allowed (p : ℤ) := Or.inr ⟨p, hp, Or.inl rfl⟩

theorem allowed_neg_prime {p : ℕ} (hp : p.Prime) : allowed (-(p : ℤ)) :=
  Or.inr ⟨p, hp, Or.inr rfl⟩

/-- `p / q` is a root of `q X - p`. -/
theorem inP_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : InP ((p : ℂ) / q) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  refine ⟨C (q : ℤ) * X - C (p : ℤ), ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f : ℤ[X] => f.coeff 1) h
    simp at this
    exact hq.ne_zero (by exact_mod_cast this)
  · intro i
    rw [coeff_sub, coeff_C_mul_X, coeff_C]
    rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
    · have : i = 0 := by omega
      subst this
      simpa using allowed_neg_prime hp
    · simpa using allowed_prime hq
    · rw [if_neg (by omega), if_neg (by omega)]
      exact Or.inl (by simp)
  · simp
    field_simp
    ring

/-- Rational root theorem, read in `ℂ`: if `m / n` (coprime, `n ≠ 0`) is a root of `f`, then
`n` divides the leading coefficient of `f`. -/
theorem den_dvd (f : ℤ[X]) (m n : ℤ) (hcop : IsCoprime n m) (hn : n ≠ 0)
    (h : aeval ((m : ℂ) / n) f = 0) : n ∣ f.leadingCoeff := by
  have hq : aeval ((m : ℚ) / n) f = 0 := by
    have e : aeval (algebraMap ℚ ℂ ((m : ℚ) / n)) f = algebraMap ℚ ℂ (aeval ((m : ℚ) / n) f) :=
      aeval_algebraMap_apply ℂ _ f
    have e2 : algebraMap ℚ ℂ ((m : ℚ) / n) = (m : ℂ) / n := by simp
    rw [e2, h] at e
    exact (map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).1 e.symm
  have hd := den_dvd_of_is_root (A := ℤ) (K := ℚ) hq
  set r : ℚ := (m : ℚ) / n
  have e := IsFractionRing.mk'_num_den' ℤ r
  have hD : ((IsFractionRing.den ℤ r : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.coe_ne_zero _
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have e3 : ((IsFractionRing.num ℤ r : ℤ) : ℚ) * n = m * (IsFractionRing.den ℤ r : ℤ) := by
    simp only [algebraMap_int_eq, eq_intCast] at e
    rw [div_eq_iff hD] at e
    rw [e]
    simp only [r]
    field_simp
  have e4 : (IsFractionRing.num ℤ r : ℤ) * n = m * (IsFractionRing.den ℤ r : ℤ) := by
    exact_mod_cast e3
  have : n ∣ (IsFractionRing.den ℤ r : ℤ) * m := ⟨IsFractionRing.num ℤ r, by rw [mul_comm _ m, ← e4, mul_comm]⟩
  exact (hcop.dvd_of_dvd_mul_right this).trans hd

/-- A root `m / n` (coprime) of a nonzero polynomial with allowed coefficients has a
denominator `n` dividing a prime. -/
theorem not_inP (m n : ℤ) (hcop : IsCoprime n m) (hn : n ≠ 0)
    (hbad : ∀ p : ℕ, p.Prime → ¬ n ∣ (p : ℤ)) : ¬ InP ((m : ℂ) / n) := by
  rintro ⟨f, hf, hall, hroot⟩
  have hd := den_dvd f m n hcop hn hroot
  rcases hall f.natDegree with h0 | ⟨p, hp, hp' | hp'⟩
  · exact hf (leadingCoeff_eq_zero.1 h0)
  · rw [leadingCoeff, hp'] at hd
    exact hbad p hp hd
  · rw [leadingCoeff, hp', dvd_neg] at hd
    exact hbad p hp hd

theorem bad9 : ∀ p : ℕ, p.Prime → ¬ (9 : ℤ) ∣ (p : ℤ) := by
  intro p hp h
  have h' : 9 ∣ p := by exact_mod_cast h
  rcases hp.eq_one_or_self_of_dvd 9 h' with h1 | h1
  · norm_num at h1
  · subst h1; norm_num at hp

theorem bad15 : ∀ p : ℕ, p.Prime → ¬ (15 : ℤ) ∣ (p : ℤ) := by
  intro p hp h
  have h' : 15 ∣ p := by exact_mod_cast h
  rcases hp.eq_one_or_self_of_dvd 15 h' with h1 | h1
  · norm_num at h1
  · subst h1; norm_num at hp

end W62mo379877

open W62mo379877 in
theorem OMA.solution : type_of% @OMA.S_mo_379877_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
    refine ⟨-(p : ℤ), q, allowed_neg_prime hp, allowed_prime hq, by exact_mod_cast hq.ne_zero, ?_⟩
    push_cast
    field_simp
    ring
  · refine ⟨(2 : ℕ) / (3 : ℕ), (2 : ℕ) / (3 : ℕ), inP_ratio Nat.prime_two Nat.prime_three,
      inP_ratio Nat.prime_two Nat.prime_three, ?_⟩
    have e : ((2 : ℕ) : ℂ) / (3 : ℕ) * ((2 : ℕ) / (3 : ℕ)) = ((4 : ℤ) : ℂ) / ((9 : ℤ) : ℂ) := by
      push_cast; norm_num
    rw [e]
    exact not_inP 4 9 (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) bad9
  · refine ⟨(2 : ℕ) / (3 : ℕ), (2 : ℕ) / (5 : ℕ), inP_ratio Nat.prime_two Nat.prime_three,
      inP_ratio Nat.prime_two Nat.prime_five, ?_⟩
    have e : ((2 : ℕ) : ℂ) / (3 : ℕ) + ((2 : ℕ) / (5 : ℕ)) = ((16 : ℤ) : ℂ) / ((15 : ℤ) : ℂ) := by
      push_cast; norm_num
    rw [e]
    exact not_inP 16 15 (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) bad15
