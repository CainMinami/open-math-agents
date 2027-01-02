import OMAStatements.S_oeis_a235343
import Mathlib

/-!
# A235343 (Sun, Conjecture 4.6): a counterexample at n = 267497

This file disproves `OMA.S_oeis_a235343.main`. For `n = 267497` no `k` works.

Credit: the counterexample and the method are from the Lean development `Sun46` in
github.com/ryan-opatka/settled-conjectures by Ryan Opatka (commit 065214a1), licensed under the
Apache License 2.0, which this port keeps. Changes made here: ported to Lean 4.33 and the Mathlib
of this project; the stored table of strict partition values is replaced by compositeness
certificates checked directly against the digits of the packed number `Kq`; the sweep over `k`
uses a faster totient and checks `k` together with `n - k`; all modules joined into one file.

The sections below follow the modules of the original, in dependency order.
-/

/-! ## Module Statement -/

/-!
# A conjecture of Zhi-Wei Sun on twin primes and strict partitions

Z.-W. Sun, *Problems on combinatorial properties of primes*, arXiv:1402.6641, Conjecture 4.6
(also part (i) of the conjecture in OEIS A235343):

> For any integer `n ≥ 60`, there is a positive integer `k < n` such that `m ± 1` and
> `q(m) + 1` are all prime, where `m = φ(k) + φ(n - k)/4`.

Here `φ` is Euler's totient function and `q(m)` is the number of partitions of `m` into
distinct parts (the strict partition function, OEIS A000009).

This file only states the conjecture. `m = φ(k) + φ(n - k)/4` is read as an equation between
rational numbers, so `m ± 1` can be prime only when `m` is a natural number with
`4 * m = 4 * φ k + φ (n - k)`.
-/

namespace Sun46

open Nat

/-- The strict partition function: the number of partitions of `m` into distinct parts. -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- `k` works for `n`: `0 < k < n`, and `m = φ(k) + φ(n - k)/4` is a natural number with
`m - 1`, `m + 1` and `q(m) + 1` all prime. -/
def Works (n k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ ∃ m : ℕ, 4 * m = 4 * φ k + φ (n - k) ∧
    (m - 1).Prime ∧ (m + 1).Prime ∧ (q m + 1).Prime

/-- Sun's Conjecture 4.6. -/
def Conjecture : Prop := ∀ n : ℕ, 60 ≤ n → ∃ k, Works n k

/-- The reading above agrees with the literal one over the rationals. -/
theorem works_iff_rat (n k : ℕ) :
    Works n k ↔ 0 < k ∧ k < n ∧ ∃ m : ℕ, (m : ℚ) = φ k + (φ (n - k) : ℚ) / 4 ∧
      (m - 1).Prime ∧ (m + 1).Prime ∧ (q m + 1).Prime := by
  have key : ∀ m : ℕ, 4 * m = 4 * φ k + φ (n - k) ↔ (m : ℚ) = φ k + (φ (n - k) : ℚ) / 4 := by
    intro m
    constructor
    · intro h
      have h' : (4 : ℚ) * m = 4 * φ k + φ (n - k) := by exact_mod_cast h
      linarith
    · intro h
      have h' : (4 : ℚ) * m = 4 * φ k + φ (n - k) := by linarith
      exact_mod_cast h'
  simp only [Works, key]

end Sun46

/-! ## Module Arith -/

/-!
# Fast arithmetic for the kernel

Everything here is about numbers below `521 ^ 2 = 271441`.

* `P` is the product of the primes below `521`, so a number `x` in `(509, 271441)` is prime
  exactly when `Nat.gcd x P = 1`. The kernel computes that `gcd` in one step.
* `phiF` computes Euler's totient by splitting off one small prime factor at a time.
* `powMod` is square-and-multiply, used for Fermat's test.

The functions are written with `Nat.beq`, `Nat.ble` and `cond`, which the kernel evaluates
quickly, and each is proved equal to what it is meant to compute.
-/

namespace Sun46

open Nat

/-- The primes below `521`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509]

/-- The product of the primes below `521`. -/
def P : ℕ := 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030

theorem P_eq : P = smallPrimes.prod := by decide +kernel

theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have key : ∀ p ∈ smallPrimes, 2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1 := by decide +kernel
  intro p hp
  exact Nat.prime_def_lt.mpr (key p hp)

theorem mem_smallPrimes {p : ℕ} (hp : p.Prime) (h : p < 521) : p ∈ smallPrimes := by
  have key : ∀ p < 521, (2 ≤ p ∧ ∀ m < p, m ∣ p → m = 1) → p ∈ smallPrimes := by
    decide +kernel
  exact key p h (Nat.prime_def_lt.mp hp)

theorem smallPrimes_le : ∀ p ∈ smallPrimes, p ≤ 509 := by decide +kernel

theorem dvd_P {p : ℕ} (hp : p ∈ smallPrimes) : p ∣ P := by
  rw [P_eq]
  exact List.dvd_prod hp

/-- A number below `521 ^ 2` with no prime factor below `521` is prime. -/
theorem prime_of_no_small {x : ℕ} (h2 : 2 ≤ x) (hx : x < 271441)
    (h : ∀ p ∈ smallPrimes, ¬ p ∣ x) : x.Prime := by
  by_contra hnp
  have hmf : (x.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : x.minFac < 521 := by
    by_contra hge
    have h521 : 521 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact h _ (mem_smallPrimes hmf hlt) (Nat.minFac_dvd x)

theorem prime_of_gcd {x : ℕ} (h2 : 2 ≤ x) (hx : x < 271441) (h : Nat.gcd x P = 1) :
    x.Prime :=
  prime_of_no_small h2 hx fun p hp hpx => by
    have hd : p ∣ Nat.gcd x P := Nat.dvd_gcd hpx (dvd_P hp)
    rw [h] at hd
    exact (smallPrimes_prime p hp).one_lt.ne' (Nat.dvd_one.mp hd)

theorem gcd_of_prime {x : ℕ} (hx : 509 < x) (hp : x.Prime) : Nat.gcd x P = 1 := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd => ?_
  rw [P_eq] at hdvd
  obtain ⟨a, ha, hxa⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hdvd
  have hEq := (Nat.prime_dvd_prime_iff_eq hp (smallPrimes_prime a ha)).mp hxa
  have hle := smallPrimes_le a ha
  omega

/-! ### Euler's totient -/

/-- The first element of the list that divides `k`, or `0` if there is none. -/
def firstDiv (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => bif Nat.beq (k % p) 0 then p else firstDiv k ps

theorem firstDiv_spec (k : ℕ) : ∀ L : List ℕ, (∀ p ∈ L, p ≠ 0) →
    (firstDiv k L = 0 ∧ ∀ p ∈ L, ¬ p ∣ k) ∨ (firstDiv k L ∈ L ∧ firstDiv k L ∣ k)
  | [], _ => Or.inl ⟨rfl, by simp⟩
  | p :: ps, h => by
    by_cases hd : k % p = 0
    · right
      have hb : Nat.beq (k % p) 0 = true := by rw [hd]; rfl
      simp only [firstDiv, hb, Bool.cond_true]
      exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hd⟩
    · have hb : Nat.beq (k % p) 0 = false := by
        cases hbb : Nat.beq (k % p) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbb) hd
      simp only [firstDiv, hb, Bool.cond_false]
      rcases firstDiv_spec k ps (fun x hx => h x (List.mem_cons_of_mem _ hx)) with
        ⟨h0, hn⟩ | ⟨hm, hdv⟩
      · left
        refine ⟨h0, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun hx => hd (Nat.mod_eq_zero_of_dvd hx)
        · exact hn x hx'
      · right
        exact ⟨List.mem_cons_of_mem _ hm, hdv⟩

/-- Euler's totient, by splitting off one prime factor below `521` at a time. The first
argument bounds the number of steps. -/
def phiAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, k =>
    bif Nat.ble k 1 then 1
    else bif Nat.beq (Nat.gcd k P) 1 then k - 1
    else bif Nat.beq (firstDiv k smallPrimes) 0 then k - 1
    else bif Nat.beq ((k / firstDiv k smallPrimes) % firstDiv k smallPrimes) 0 then
      firstDiv k smallPrimes * phiAux f (k / firstDiv k smallPrimes)
    else (firstDiv k smallPrimes - 1) * phiAux f (k / firstDiv k smallPrimes)

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_true_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

theorem phiAux_eq : ∀ f k : ℕ, 1 ≤ k → k < 2 ^ f → k < 271441 → phiAux f k = φ k
  | 0, k, h1, hf, _ => by simp at hf; omega
  | f + 1, k, h1, hf, hk => by
    by_cases hk1 : k ≤ 1
    · have : k = 1 := by omega
      subst this
      simp [phiAux]
      rfl
    have hble : Nat.ble k 1 = false := by
      cases hb : Nat.ble k 1
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hk1
    by_cases hg : Nat.gcd k P = 1
    · have hp : k.Prime := prime_of_gcd (by omega) hk hg
      simp only [phiAux, hble, Bool.cond_false, beq_true_of_eq hg, Bool.cond_true]
      exact (Nat.totient_prime hp).symm
    simp only [phiAux, hble, Bool.cond_false, beq_false_of_ne hg]
    have hpos : ∀ p ∈ smallPrimes, p ≠ 0 := fun p hp => (smallPrimes_prime p hp).pos.ne'
    rcases firstDiv_spec k smallPrimes hpos with ⟨h0, hn⟩ | ⟨hm, hdv⟩
    · have hp : k.Prime := prime_of_no_small (by omega) hk hn
      simp only [beq_true_of_eq h0, Bool.cond_true]
      exact (Nat.totient_prime hp).symm
    · generalize firstDiv k smallPrimes = p at hm hdv ⊢
      have hpp : p.Prime := smallPrimes_prime p hm
      have hp0 : p ≠ 0 := hpp.pos.ne'
      simp only [beq_false_of_ne hp0, Bool.cond_false]
      obtain ⟨r, rfl⟩ := hdv
      have hr : p * r / p = r := Nat.mul_div_cancel_left r hpp.pos
      rw [hr]
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; simp at h1
        · exact h
      have hrf : r < 2 ^ f := by
        have h2 : 2 * r ≤ p * r := Nat.mul_le_mul_right r hpp.two_le
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hrk : r < 271441 := by
        have h2 : 2 * r ≤ p * r := Nat.mul_le_mul_right r hpp.two_le
        omega
      have ih := phiAux_eq f r hr1 hrf hrk
      by_cases hd : r % p = 0
      · simp only [beq_true_of_eq hd, Bool.cond_true, ih]
        exact (Nat.totient_mul_of_prime_of_dvd hpp (Nat.dvd_of_mod_eq_zero hd)).symm
      · simp only [beq_false_of_ne hd, Bool.cond_false, ih]
        exact (Nat.totient_mul_of_prime_of_not_dvd hpp
          (fun h => hd (Nat.mod_eq_zero_of_dvd h))).symm

/-- Euler's totient for arguments below `521 ^ 2`. -/
def phiF (k : ℕ) : ℕ := phiAux 19 k

theorem phiF_eq {k : ℕ} (h1 : 1 ≤ k) (hk : k < 271441) : phiF k = φ k :=
  phiAux_eq 19 k h1 (by omega) hk

/-! ### Modular powers and Fermat's test -/

/-- `a ^ e % N` by repeated squaring. The first argument bounds the number of bits of `e`. -/
def powMod (a N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % N
  | f + 1, e =>
    bif Nat.beq e 0 then 1 % N
    else bif Nat.beq (e % 2) 0 then
      (powMod a N f (e / 2) * powMod a N f (e / 2)) % N
    else (powMod a N f (e / 2) * powMod a N f (e / 2) % N * a) % N

theorem powMod_eq (a N : ℕ) : ∀ f e : ℕ, e < 2 ^ f → powMod a N f e = a ^ e % N
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this; simp [powMod]
  | f + 1, e, h => by
    by_cases he : e = 0
    · subst he; simp [powMod]
    have hhalf : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    have ih := powMod_eq a N f (e / 2) hhalf
    simp only [powMod, beq_false_of_ne he, Bool.cond_false, ih]
    by_cases h2 : e % 2 = 0
    · simp only [beq_true_of_eq h2, Bool.cond_true]
      have he2 : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he2, pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [beq_false_of_ne h2, Bool.cond_false]
      have he2 : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he2, pow_succ, pow_add]
      rw [Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a N, Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) N]
      simp [Nat.mul_mod]

/-- Fermat's test to base `2`. -/
theorem not_prime_of_fermat {N : ℕ} (hN : 2 < N) (h : 2 ^ (N - 1) % N ≠ 1) : ¬ N.Prime := by
  intro hp
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => by
      have := Nat.le_of_dvd (by norm_num) hd
      omega
  have hmod := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hmod
  have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  exact h (by rw [hmod, h1])

end Sun46

/-! ## Module Recurrence -/

/-!
# A recurrence for the strict partition function

Write `c n` for the coefficient of `x ^ n` in Euler's product `∏ (1 - x ^ i)`, which by the
pentagonal number theorem is `(-1) ^ k` if `n = k (3 k - 1) / 2` and `0` otherwise. From

  `∏ (1 + x ^ i) * ∏ (1 - x ^ i) = ∏ (1 - x ^ (2 i))`

we get, for every `n`,

  `∑_{a + b = n} q a * c b = c (n / 2)` if `n` is even, and `0` if `n` is odd.

Both infinite products are in Mathlib (`Nat.Partition.hasProd_powerSeriesMk_card_countRestricted`
and `PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq`); here they are only combined.
-/

namespace Sun46

open Finset PowerSeries Filter
open scoped PowerSeries.WithPiTopology

/-- The coefficients of Euler's product `∏ (1 - x ^ i)`. -/
noncomputable def pc (n : ℕ) : ℤ := (PowerSeries.pentagonalSeries ℤ).coeff n

/-- Finite stages of `∏ (1 + x ^ i)` eventually have the right coefficients. -/
theorem eventually_coeff_distinct (d : ℕ) :
    ∀ᶠ s : Finset ℕ in atTop, (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)).coeff d = (q d : ℤ) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by norm_num)
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d
  rw [nhds_discrete, tendsto_pure] at hd
  filter_upwards [hd] with s hs
  have hf : ∀ i : ℕ, (∑ j ∈ range 2, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) = 1 + X ^ (i + 1) := by
    intro i
    simp [Finset.sum_range_succ]
  simp only [hf] at hs
  rw [hs, PowerSeries.coeff_mk, Nat.Partition.countRestricted_two, q]

/-- Finite stages of `∏ (1 - x ^ i)` eventually have the right coefficients. -/
theorem eventually_coeff_euler (d : ℕ) :
    ∀ᶠ s : Finset ℕ in atTop, (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)).coeff d = pc d :=
  PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d

/-- A finite product of polynomials `1 - x ^ e`, read as a power series. -/
theorem coe_prod_one_sub (s : Finset ℕ) (e : ℕ → ℕ) :
    ((∏ i ∈ s, (1 - Polynomial.X ^ e i : Polynomial ℤ) : Polynomial ℤ) : ℤ⟦X⟧) =
      ∏ i ∈ s, (1 - X ^ e i : ℤ⟦X⟧) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- Substituting `x ^ 2` for `x` in a finite stage of Euler's product. -/
theorem coeff_prod_sq (s : Finset ℕ) (n : ℕ) :
    (∏ i ∈ s, (1 - X ^ (2 * (i + 1)) : ℤ⟦X⟧)).coeff n =
      if 2 ∣ n then (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)).coeff (n / 2) else 0 := by
  have hexp : Polynomial.expand ℤ 2 (∏ i ∈ s, (1 - Polynomial.X ^ (i + 1) : Polynomial ℤ)) =
      ∏ i ∈ s, (1 - Polynomial.X ^ (2 * (i + 1)) : Polynomial ℤ) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
  rw [← coe_prod_one_sub s fun i => 2 * (i + 1), ← coe_prod_one_sub s fun i => i + 1,
    Polynomial.coeff_coe, Polynomial.coeff_coe, ← hexp, Polynomial.coeff_expand (by norm_num)]

/-- The recurrence. -/
theorem conv (n : ℕ) :
    ∑ p ∈ antidiagonal n, (q p.1 : ℤ) * pc p.2 = if 2 ∣ n then pc (n / 2) else 0 := by
  have hA : ∀ᶠ s : Finset ℕ in atTop, ∀ d ∈ range (n + 1),
      (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)).coeff d = (q d : ℤ) :=
    (Filter.eventually_all_finset _).mpr fun d _ => eventually_coeff_distinct d
  have hB : ∀ᶠ s : Finset ℕ in atTop, ∀ d ∈ range (n + 1),
      (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)).coeff d = pc d :=
    (Filter.eventually_all_finset _).mpr fun d _ => eventually_coeff_euler d
  obtain ⟨s, hsA, hsB⟩ := (hA.and hB).exists
  have hprod : (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)) * (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) =
      ∏ i ∈ s, (1 - X ^ (2 * (i + 1)) : ℤ⟦X⟧) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  have hc := congrArg (PowerSeries.coeff n) hprod
  rw [PowerSeries.coeff_mul, coeff_prod_sq] at hc
  have hlhs : ∑ p ∈ antidiagonal n, (q p.1 : ℤ) * pc p.2 =
      ∑ p ∈ antidiagonal n, (∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧)).coeff p.1 *
        (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)).coeff p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hsA p.1 (Finset.mem_range.mpr (by omega)), hsB p.2 (Finset.mem_range.mpr (by omega))]
  rw [hlhs, hc]
  split_ifs with h2
  · exact hsB (n / 2) (Finset.mem_range.mpr (by omega))
  · rfl

end Sun46

/-! ## Module Bound -/

/-!
# A size bound for the strict partition function

For `0 ≤ x`, `q n * x ^ n ≤ ∏ (1 + x ^ i) ≤ exp (∑ x ^ i)`. With `x = 516 / 517` the sum is at
most `516`, which gives `q n ≤ exp 516 * (517 / 516) ^ n`, and so `q n < 2 ^ 1504` for
`n ≤ 267228`. (The truth is about `2 ^ 1338` at the top of that range.)
-/

namespace Sun46

open Finset PowerSeries Filter

/-- Some finite stage of `∏ (1 + x ^ i)`, as a polynomial with natural coefficients, has
`q d` as its coefficient of `x ^ d`. -/
theorem exists_stage (d : ℕ) : ∃ s : Finset ℕ,
    (∏ i ∈ s, (1 + Polynomial.X ^ (i + 1) : Polynomial ℕ)).coeff d = q d := by
  obtain ⟨s, hs⟩ := (eventually_coeff_distinct d).exists
  refine ⟨s, ?_⟩
  have hmap : ((∏ i ∈ s, (1 + Polynomial.X ^ (i + 1) : Polynomial ℕ)).map (Nat.castRingHom ℤ) :
      Polynomial ℤ) = ∏ i ∈ s, (1 + Polynomial.X ^ (i + 1) : Polynomial ℤ) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hcoe : ((∏ i ∈ s, (1 + Polynomial.X ^ (i + 1) : Polynomial ℤ) : Polynomial ℤ) : ℤ⟦X⟧) =
      ∏ i ∈ s, (1 + X ^ (i + 1) : ℤ⟦X⟧) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [← hcoe, Polynomial.coeff_coe, ← hmap, Polynomial.coeff_map] at hs
  have hs' : (((∏ i ∈ s, (1 + Polynomial.X ^ (i + 1) : Polynomial ℕ)).coeff d : ℕ) : ℤ) =
      (q d : ℤ) := by simpa using hs
  exact_mod_cast hs'

/-- `q n * x ^ n ≤ exp (∑ x ^ i)` over some finite set of exponents. -/
theorem q_mul_pow_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ s : Finset ℕ, (q n : ℝ) * x ^ n ≤ Real.exp (∑ i ∈ s, x ^ (i + 1)) := by
  obtain ⟨s, hs⟩ := exists_stage n
  refine ⟨s, ?_⟩
  set p : Polynomial ℕ := ∏ i ∈ s, (1 + Polynomial.X ^ (i + 1) : Polynomial ℕ) with hp
  have heval : p.eval₂ (Nat.castRingHom ℝ) x = ∏ i ∈ s, (1 + x ^ (i + 1)) := by
    rw [hp, ← Polynomial.coe_eval₂RingHom, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, map_one, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hterm : ∀ i, 0 ≤ (Nat.castRingHom ℝ) (p.coeff i) * x ^ i := fun i =>
    mul_nonneg (by simp) (pow_nonneg hx i)
  have h1 : (q n : ℝ) * x ^ n ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
    rw [Polynomial.eval₂_eq_sum_range]
    by_cases hn : n ≤ p.natDegree
    · have := Finset.single_le_sum (f := fun i => (Nat.castRingHom ℝ) (p.coeff i) * x ^ i)
        (fun i _ => hterm i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      simpa [hs] using this
    · have h0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq : q n = 0 := by rw [← hs, h0]
      rw [hq]
      simpa using Finset.sum_nonneg fun i _ => hterm i
  have h2 : ∏ i ∈ s, (1 + x ^ (i + 1)) ≤ Real.exp (∑ i ∈ s, x ^ (i + 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
    have := Real.add_one_le_exp (x ^ (i + 1))
    linarith
  exact h1.trans (heval ▸ h2)

theorem geom_bound (M : ℕ) : ∑ i ∈ range M, ((516 : ℝ) / 517) ^ (i + 1) ≤ 516 := by
  have key : ∀ M : ℕ, ∑ i ∈ range M, ((516 : ℝ) / 517) ^ (i + 1) =
      516 * (1 - ((516 : ℝ) / 517) ^ M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  rw [key]
  have : (0 : ℝ) ≤ ((516 : ℝ) / 517) ^ M := by positivity
  linarith

theorem pow_bound : (517 : ℕ) ^ 267228 ≤ 2 ^ 747 * 516 ^ 267228 := by decide +kernel

/-- Every `q n` with `n ≤ 267228` fits in `1504` bits. -/
theorem q_lt (n : ℕ) (hn : n ≤ 267228) : q n < 2 ^ 1504 := by
  obtain ⟨s, hs⟩ := q_mul_pow_le n ((516 : ℝ) / 517) (by norm_num)
  have hsum : ∑ i ∈ s, ((516 : ℝ) / 517) ^ (i + 1) ≤ 516 := by
    refine le_trans ?_ (geom_bound (s.sup id + 1))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hexp : Real.exp 516 < 2 ^ 745 := by
    have h1 : Real.exp 516 = Real.exp 1 ^ 516 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 516 < (2.7182818286 : ℝ) ^ 516 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ ≤ 2 ^ 745 := by
          have hnat : (13591409143 : ℕ) ^ 516 ≤ 2 ^ 745 * 5000000000 ^ 516 := by decide +kernel
          have he : (2.7182818286 : ℝ) = 13591409143 / 5000000000 := by norm_num
          rw [he, div_pow, div_le_iff₀ (by positivity)]
          exact_mod_cast hnat
  have hq : (q n : ℝ) * ((516 : ℝ) / 517) ^ n < 2 ^ 745 :=
    lt_of_le_of_lt (hs.trans (Real.exp_le_exp.mpr hsum)) hexp
  have hpowR : ((517 : ℝ) / 516) ^ n ≤ 2 ^ 747 := by
    have h1 : ((517 : ℝ) / 516) ^ n ≤ ((517 : ℝ) / 516) ^ 267228 :=
      pow_le_pow_right₀ (by norm_num) hn
    have h2 : ((517 : ℝ) / 516) ^ 267228 ≤ 2 ^ 747 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast pow_bound
    exact h1.trans h2
  have hinv : (q n : ℝ) = (q n : ℝ) * ((516 : ℝ) / 517) ^ n * ((517 : ℝ) / 516) ^ n := by
    rw [mul_assoc, ← mul_pow]; norm_num
  have hfin : (q n : ℝ) < 2 ^ 1504 := by
    have hnn : (0 : ℝ) ≤ (q n : ℝ) * ((516 : ℝ) / 517) ^ n := by positivity
    calc (q n : ℝ) = (q n : ℝ) * ((516 : ℝ) / 517) ^ n * ((517 : ℝ) / 516) ^ n := hinv
      _ ≤ (q n : ℝ) * ((516 : ℝ) / 517) ^ n * 2 ^ 747 := mul_le_mul_of_nonneg_left hpowR hnn
      _ < 2 ^ 745 * 2 ^ 747 := by
          apply mul_lt_mul_of_pos_right hq (by positivity)
      _ ≤ 2 ^ 1504 := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact_mod_cast hfin

end Sun46

/-! ## Module Kronecker -/

/-!
# The recurrence, evaluated at a large power of two

Let `B` be a power of two and `β` its image in `ZMod (B ^ (N + 1))`. Evaluating the recurrence of
`Sun46/Recurrence.lean` at `x = β` gives one identity between three numbers:

  `(∑_{a ≤ N} q a * β ^ a) * Φ(β) = Φ(β ^ 2)`,

where `Φ(γ) = ∑_j (-1) ^ j * (γ ^ gNeg j - γ ^ gPos j)` is the pentagonal series, a sum of a few
hundred powers of `γ`. Since `Φ(β)` is invertible, the identity determines the first factor,
whose base `B` digits are the numbers `q a`.
-/

namespace Sun46

open Finset PowerSeries Filter
open scoped PowerSeries.WithPiTopology

/-- The pentagonal number `k (3 k - 1) / 2` at `k = -j`. -/
def gNeg (j : ℕ) : ℕ := j * (3 * j + 1) / 2

/-- The pentagonal number `k (3 k - 1) / 2` at `k = j + 1`. -/
def gPos (j : ℕ) : ℕ := (j + 1) * (3 * j + 2) / 2

theorem pentagonal_neg_nat (j : ℕ) : pentagonal (-(j : ℤ)) = gNeg j := by
  have h := two_mul_natCast_pentagonal_neg (j : ℤ)
  have h' : 2 * pentagonal (-(j : ℤ)) = j * (3 * j + 1) := by exact_mod_cast h
  unfold gNeg
  generalize j * (3 * j + 1) = t at h' ⊢
  omega

theorem pentagonal_succ_nat (j : ℕ) : pentagonal ((j : ℤ) + 1) = gPos j := by
  have h := two_mul_natCast_pentagonal ((j : ℤ) + 1)
  have h' : 2 * pentagonal ((j : ℤ) + 1) = (j + 1) * (3 * j + 2) := by
    have e : ((j : ℤ) + 1) * (3 * ((j : ℤ) + 1) - 1) = (((j + 1) * (3 * j + 2) : ℕ) : ℤ) := by
      push_cast; ring
    rw [e] at h
    exact_mod_cast h
  unfold gPos
  generalize (j + 1) * (3 * j + 2) = t at h' ⊢
  omega

theorem gNeg_mono {i j : ℕ} (h : i ≤ j) : gNeg i ≤ gNeg j :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem gNeg_le_gPos (j : ℕ) : gNeg j ≤ gPos j :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

/-- The first `J` pairs of terms of the pentagonal series, as a polynomial. -/
noncomputable def pentPoly (J : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range J, (-1) ^ j * (Polynomial.X ^ gNeg j - Polynomial.X ^ gPos j)

theorem coe_pentPoly (J : ℕ) : ((pentPoly J : Polynomial ℤ) : ℤ⟦X⟧) =
    ∑ j ∈ range J, (-1) ^ j * (X ^ gNeg j - X ^ gPos j) := by
  rw [pentPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, map_sub, map_pow, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- Below `gNeg J` the pentagonal series agrees with its first `J` pairs of terms. -/
theorem pc_eq_coeff_pentPoly {L J d : ℕ} (hJ : L < gNeg J) (hd : d ≤ L) :
    pc d = (pentPoly J).coeff d := by
  have h := PowerSeries.WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries ℤ
  simp only [pentagonal_neg_nat, pentagonal_succ_nat] at h
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd' := h d
  rw [nhds_discrete, tendsto_pure] at hd'
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hd'
  have hs := hs0 (s0 ∪ range J) Finset.subset_union_left
  rw [← Polynomial.coeff_coe, coe_pentPoly, pc, ← hs, map_sum, map_sum]
  refine (Finset.sum_subset Finset.subset_union_right fun j _ hj => ?_).symm
  have hjJ : J ≤ j := by simpa using hj
  have h1 : d ≠ gNeg j := by have := gNeg_mono hjJ; omega
  have h2 : d ≠ gPos j := by have := gNeg_mono hjJ; have := gNeg_le_gPos j; omega
  rcases neg_one_pow_eq_or ℤ⟦X⟧ j with hsgn | hsgn <;>
    simp [hsgn, PowerSeries.coeff_X_pow, h1, h2]

section Eval

variable {R : Type*} [CommRing R]

/-- The pentagonal series evaluated at `γ`, when the powers of `γ` above `L` vanish. -/
theorem sum_pc_eq {L J : ℕ} (hJ : L < gNeg J) (γ : R) (hγ : ∀ g, L < g → γ ^ g = 0) :
    ∑ d ∈ range (L + 1), ((pc d : ℤ) : R) * γ ^ d =
      ∑ j ∈ range J, (-1) ^ j * (γ ^ gNeg j - γ ^ gPos j) := by
  have hev : (pentPoly J).eval₂ (Int.castRingHom R) γ =
      ∑ j ∈ range J, (-1) ^ j * (γ ^ gNeg j - γ ^ gPos j) := by
    rw [pentPoly, ← Polynomial.coe_eval₂RingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_neg, map_one, map_sub, map_pow, map_pow,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hsub : range (L + 1) ⊆ range (max (L + 1) ((pentPoly J).natDegree + 1)) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  rw [← hev, Polynomial.eval₂_eq_sum_range' (Int.castRingHom R)
    (n := max (L + 1) ((pentPoly J).natDegree + 1)) (by omega) γ,
    ← Finset.sum_subset hsub
      (f := fun i => (Int.castRingHom R) ((pentPoly J).coeff i) * γ ^ i) (fun i _ hi' => by
        have hLi : L < i := by simpa using hi'
        rw [hγ i hLi, mul_zero])]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdL : d ≤ L := by simpa [Nat.lt_succ_iff] using hd
  rw [pc_eq_coeff_pentPoly hJ hdL]
  simp

/-- Only even exponents: substitute `β ^ 2`. -/
theorem sum_even_reindex (N : ℕ) (f : ℕ → R) (β : R) :
    ∑ n ∈ range (N + 1), (if 2 ∣ n then f (n / 2) else 0) * β ^ n =
      ∑ b ∈ range (N / 2 + 1), f b * (β ^ 2) ^ b := by
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n / 2) (fun b => 2 * b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, Dvd.intro _ rfl⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro b _
    simp
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [← pow_mul, Nat.mul_div_cancel' hn.2]

end Eval

/-- The recurrence at `x = B` in `ZMod (B ^ (N + 1))`. -/
theorem star (B N M : ℕ) (hM : M = B ^ (N + 1)) :
    (∑ a ∈ range (N + 1), ((q a : ℤ) : ZMod M) * (B : ZMod M) ^ a) *
      (∑ b ∈ range (N + 1), ((pc b : ℤ) : ZMod M) * (B : ZMod M) ^ b) =
    ∑ n ∈ range (N + 1),
      (((if 2 ∣ n then pc (n / 2) else 0 : ℤ) : ℤ) : ZMod M) * (B : ZMod M) ^ n := by
  have hdvd : (Polynomial.X : Polynomial ℤ) ^ (N + 1) ∣
      PowerSeries.trunc (N + 1) (PowerSeries.mk fun n => (q n : ℤ)) *
        PowerSeries.trunc (N + 1) (PowerSeries.pentagonalSeries ℤ) -
      PowerSeries.trunc (N + 1)
        (PowerSeries.mk fun n => if 2 ∣ n then pc (n / 2) else 0) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, sub_eq_zero, PowerSeries.coeff_trunc,
      if_pos hd, PowerSeries.coeff_mk, ← conv d]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega),
      if_pos (by omega), PowerSeries.coeff_mk]
    rfl
  obtain ⟨R', hR⟩ := hdvd
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod M)) (B : ZMod M)) hR
  have hB : (B : ZMod M) ^ (N + 1) = 0 := by
    rw [← Nat.cast_pow, ← hM]
    exact ZMod.natCast_self M
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, hB, zero_mul, sub_eq_zero, PowerSeries.eval₂_trunc_eq_sum_range,
    PowerSeries.eval₂_trunc_eq_sum_range, PowerSeries.eval₂_trunc_eq_sum_range] at hev
  simpa [pc] using hev

/-- The identity between three numbers described at the top of this file. -/
theorem kron_identity (B N M J J2 : ℕ) (hM : M = B ^ (N + 1)) (hJ : N < gNeg J)
    (hJ2 : N / 2 < gNeg J2) :
    (∑ a ∈ range (N + 1), ((q a : ℕ) : ZMod M) * (B : ZMod M) ^ a) *
      (∑ j ∈ range J, (-1) ^ j * ((B : ZMod M) ^ gNeg j - (B : ZMod M) ^ gPos j)) =
    ∑ j ∈ range J2, (-1) ^ j *
      (((B : ZMod M) ^ 2) ^ gNeg j - ((B : ZMod M) ^ 2) ^ gPos j) := by
  have hB : (B : ZMod M) ^ (N + 1) = 0 := by
    rw [← Nat.cast_pow, ← hM]
    exact ZMod.natCast_self M
  have h1 : ∀ g, N < g → (B : ZMod M) ^ g = 0 := fun g hg => by
    have : g = (N + 1) + (g - (N + 1)) := by omega
    rw [this, pow_add, hB, zero_mul]
  have h2 : ∀ g, N / 2 < g → ((B : ZMod M) ^ 2) ^ g = 0 := fun g hg => by
    rw [← pow_mul]
    exact h1 _ (by omega)
  have hs := star B N M hM
  rw [sum_pc_eq hJ _ h1] at hs
  have he : ∑ n ∈ range (N + 1),
      (((if 2 ∣ n then pc (n / 2) else 0 : ℤ) : ℤ) : ZMod M) * (B : ZMod M) ^ n =
      ∑ n ∈ range (N + 1),
        (if 2 ∣ n then ((pc (n / 2) : ℤ) : ZMod M) else 0) * (B : ZMod M) ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [he, sum_even_reindex N (fun b => ((pc b : ℤ) : ZMod M)), sum_pc_eq hJ2 _ h2] at hs
  simpa using hs

end Sun46

/-! ## Module Pack -/

/-!
# Kernel-friendly big numbers

The numbers in `Sun46/Kronecker.lean`, written with operations the kernel evaluates
natively, and the lemmas that connect the two.

The kernel refuses `Nat.pow` when the result is larger than about `2 ^ (2 ^ 24)`, but not
`Nat.shiftLeft`, so powers of two are written as shifts.
-/

namespace Sun46

open Finset

/-- `x % 2 ^ L`. -/
def modP (x L : ℕ) : ℕ := Nat.land x (Nat.shiftLeft 1 L - 1)

/-- `a * 2 ^ b`, by a shift. It has a name of its own because a definition whose body is
`Nat.shiftLeft` applied to closed terms is evaluated in full, both by the front end and by the kernel,
whenever it is compared with its body. -/
def shl (a b : ℕ) : ℕ := Nat.shiftLeft a b

theorem shl_eq (a b : ℕ) : shl a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem modP_eq (x L : ℕ) : modP x L = x % 2 ^ L := by
  have h : Nat.shiftLeft 1 L = 2 ^ L := Nat.one_shiftLeft L
  rw [modP, h]
  exact Nat.and_two_pow_sub_one_eq_mod x L

/-- The exponents of the terms of the pentagonal series with sign `+`. -/
def expP (j : ℕ) : ℕ := bif Nat.beq (j % 2) 0 then gNeg j else gPos j

/-- The exponents of the terms of the pentagonal series with sign `-`. -/
def expN (j : ℕ) : ℕ := bif Nat.beq (j % 2) 0 then gPos j else gNeg j

theorem gPos_le_gNeg_succ (j : ℕ) : gPos j ≤ gNeg (j + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul (le_refl _) (by omega))

theorem expP_even {j : ℕ} (h : j % 2 = 0) : expP j = gNeg j := by
  simp [expP, beq_true_of_eq h]

theorem expP_odd {j : ℕ} (h : j % 2 = 1) : expP j = gPos j := by
  have : Nat.beq (j % 2) 0 = false := beq_false_of_ne (by omega)
  simp [expP, this]

theorem expN_even {j : ℕ} (h : j % 2 = 0) : expN j = gPos j := by
  simp [expN, beq_true_of_eq h]

theorem expN_odd {j : ℕ} (h : j % 2 = 1) : expN j = gNeg j := by
  have : Nat.beq (j % 2) 0 = false := beq_false_of_ne (by omega)
  simp [expN, this]

theorem expP_mono : Monotone expP := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [expP_even h, expP_odd (by omega)]
    exact (gNeg_mono (Nat.le_succ j)).trans (gNeg_le_gPos _)
  · rw [expP_odd h, expP_even (by omega)]
    exact gPos_le_gNeg_succ j

theorem expN_mono : Monotone expN := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [expN_even h, expN_odd (by omega)]
    exact gPos_le_gNeg_succ j
  · rw [expN_odd h, expN_even (by omega)]
    exact (gNeg_mono (Nat.le_succ j)).trans (gNeg_le_gPos _)

/-- `∑_{i < cnt} 2 ^ (w * (g (lo + i) - g lo))`, by halving. The first argument bounds the
depth. -/
def pk (g : ℕ → ℕ) (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, cnt => cnt
  | f + 1, lo, cnt =>
    bif Nat.ble cnt 1 then cnt
    else Nat.add (pk g w f lo (cnt / 2))
      (Nat.shiftLeft (pk g w f (lo + cnt / 2) (cnt - cnt / 2)) (w * (g (lo + cnt / 2) - g lo)))

theorem pk_eq (g : ℕ → ℕ) (hg : Monotone g) (w : ℕ) : ∀ f lo cnt : ℕ, cnt ≤ 2 ^ f →
    pk g w f lo cnt * 2 ^ (w * g lo) = ∑ i ∈ range cnt, 2 ^ (w * g (lo + i))
  | 0, lo, cnt, h => by
    have hc : cnt ≤ 1 := by simpa using h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp [pk]
  | f + 1, lo, cnt, h => by
    by_cases hc : cnt ≤ 1
    · have hb : Nat.ble cnt 1 = true := Nat.ble_eq_true_of_le hc
      simp only [pk, hb, Bool.cond_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp
    · have hb : Nat.ble cnt 1 = false := by
        cases hbb : Nat.ble cnt 1
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hbb) hc
      simp only [pk, hb, Bool.cond_false]
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      have h1 : cnt / 2 ≤ 2 ^ f := by omega
      have h2 : cnt - cnt / 2 ≤ 2 ^ f := by omega
      have ih1 := pk_eq g hg w f lo (cnt / 2) h1
      have ih2 := pk_eq g hg w f (lo + cnt / 2) (cnt - cnt / 2) h2
      have hle : g lo ≤ g (lo + cnt / 2) := hg (Nat.le_add_right _ _)
      have hsplit : cnt = cnt / 2 + (cnt - cnt / 2) := by omega
      have hexp : w * (g (lo + cnt / 2) - g lo) + w * g lo = w * g (lo + cnt / 2) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      calc Nat.add (pk g w f lo (cnt / 2))
            (Nat.shiftLeft (pk g w f (lo + cnt / 2) (cnt - cnt / 2))
              (w * (g (lo + cnt / 2) - g lo))) * 2 ^ (w * g lo)
          = pk g w f lo (cnt / 2) * 2 ^ (w * g lo) +
              pk g w f (lo + cnt / 2) (cnt - cnt / 2) * 2 ^ (w * g (lo + cnt / 2)) := by
            change (pk g w f lo (cnt / 2) +
              pk g w f (lo + cnt / 2) (cnt - cnt / 2) <<< (w * (g (lo + cnt / 2) - g lo))) *
                2 ^ (w * g lo) = _
            rw [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← pow_add, hexp]
        _ = ∑ i ∈ range (cnt / 2), 2 ^ (w * g (lo + i)) +
              ∑ i ∈ range (cnt - cnt / 2), 2 ^ (w * g (lo + cnt / 2 + i)) := by rw [ih1, ih2]
        _ = ∑ i ∈ range cnt, 2 ^ (w * g (lo + i)) := by
            conv_rhs => rw [hsplit, Finset.sum_range_add]
            simp only [Nat.add_assoc]

/-- The pentagonal sum in `ZMod M`, split into its two signs. -/
theorem pent_sum_cast (M B J : ℕ) :
    ∑ j ∈ range J, (-1) ^ j * ((B : ZMod M) ^ gNeg j - (B : ZMod M) ^ gPos j) =
      ((∑ j ∈ range J, B ^ expP j : ℕ) : ZMod M) - ((∑ j ∈ range J, B ^ expN j : ℕ) : ZMod M) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [expP_even h, expN_even h, (Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rw [expP_odd h, expN_odd h, (Nat.odd_iff.mpr h).neg_one_pow]
    ring

end Sun46

/-! ## Module Digits -/

/-!
# Digits of a packed table

If `K = ∑_{a < n} f a * B ^ a` with every `f a < B`, then `f m` is the base `B` digit of `K` in
position `m`. `tableOK` checks a list of claimed digits of a number, splitting the number in
halves so that the kernel never holds more than a few copies of it.
-/

namespace Sun46

open Finset

theorem sum_lt_pow (B : ℕ) (f : ℕ → ℕ) : ∀ n : ℕ, (∀ a < n, f a < B) →
    ∑ a ∈ range n, f a * B ^ a < B ^ n
  | 0, _ => by simp
  | n + 1, h => by
    have ih := sum_lt_pow B f n fun a ha => h a (by omega)
    have hn : f n + 1 ≤ B := h n (by omega)
    rw [Finset.sum_range_succ, pow_succ]
    calc ∑ a ∈ range n, f a * B ^ a + f n * B ^ n
        < B ^ n + f n * B ^ n := by omega
      _ = (f n + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ hn
      _ = B ^ n * B := by ring

theorem digit_sum (B : ℕ) (hB : 1 < B) (f : ℕ → ℕ) : ∀ n m : ℕ, (∀ a < n, f a < B) → m < n →
    (∑ a ∈ range n, f a * B ^ a) / B ^ m % B = f m
  | 0, m, _, hm => by omega
  | n + 1, m, h, hm => by
    have hpos : 0 < B ^ m := Nat.pow_pos (by omega)
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with hmn | hmn
    · have ih := digit_sum B hB f n m (fun a ha => h a (by omega)) hmn
      have hp : B ^ n = B ^ (n - m - 1) * B * B ^ m := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      have e : f n * B ^ n = f n * B ^ (n - m - 1) * B * B ^ m := by
        rw [hp]; ring
      rw [e, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right, ih]
    · have hmn' : m = n := by omega
      subst hmn'
      have hlt := sum_lt_pow B f m fun a ha => h a (by omega)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      exact Nat.mod_eq_of_lt (h m (by omega))

theorem digit_mod (X L a b : ℕ) (h : a + b ≤ L) :
    X % 2 ^ L / 2 ^ a % 2 ^ b = X / 2 ^ a % 2 ^ b := by
  have hL : 2 ^ L = 2 ^ a * 2 ^ (L - a) := by rw [← pow_add]; congr 1; omega
  rw [hL, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

/-- `tableOK w d X lo cs`: `X` holds `2 ^ d` digits in base `2 ^ w`, the positions `lo`,
`lo + 1`, ... of some larger number; check that each `(m, v)` in `cs` has digit `v` in
position `m`. -/
def tableOK (w : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, X, _, cs => cs.all fun c => Nat.beq X c.2
  | d + 1, X, lo, cs =>
    bif cs.isEmpty then true
    else tableOK w d (modP X (w * 2 ^ d)) lo (cs.filter fun c => Nat.blt c.1 (lo + 2 ^ d))
      && tableOK w d (Nat.shiftRight X (w * 2 ^ d)) (lo + 2 ^ d)
        (cs.filter fun c => Nat.ble (lo + 2 ^ d) c.1)

theorem tableOK_sound (w : ℕ) : ∀ (d X lo : ℕ) (cs : List (ℕ × ℕ)), X < 2 ^ (w * 2 ^ d) →
    tableOK w d X lo cs = true → ∀ c ∈ cs, lo ≤ c.1 → c.1 < lo + 2 ^ d →
      X / 2 ^ (w * (c.1 - lo)) % 2 ^ w = c.2
  | 0, X, lo, cs, hX, h, c, hc, h1, h2 => by
    have hc1 : c.1 = lo := by simp at h2; omega
    have hall := List.all_eq_true.mp h c hc
    have hXc : X = c.2 := Nat.eq_of_beq_eq_true hall
    have hXw : X < 2 ^ w := by simpa using hX
    rw [hc1, Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXw, hXc]
  | d + 1, X, lo, cs, hX, h, c, hc, h1, h2 => by
    unfold tableOK at h
    cases hemp : cs.isEmpty
    · rw [hemp] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rcases Nat.lt_or_ge c.1 (lo + 2 ^ d) with hlt | hge
      · have hmem : c ∈ cs.filter fun c => Nat.blt c.1 (lo + 2 ^ d) := by
          rw [List.mem_filter]
          exact ⟨hc, by simpa [Nat.blt_eq] using hlt⟩
        have hX' : modP X (w * 2 ^ d) < 2 ^ (w * 2 ^ d) := by
          rw [modP_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by norm_num))
        have ih := tableOK_sound w d _ lo _ hX' h.1 c hmem h1 hlt
        rw [modP_eq, digit_mod] at ih
        · exact ih
        · have : c.1 - lo + 1 ≤ 2 ^ d := by omega
          calc w * (c.1 - lo) + w = w * (c.1 - lo + 1) := by ring
            _ ≤ w * 2 ^ d := Nat.mul_le_mul_left w this
      · have hmem : c ∈ cs.filter fun c => Nat.ble (lo + 2 ^ d) c.1 := by
          rw [List.mem_filter]
          exact ⟨hc, Nat.ble_eq_true_of_le hge⟩
        have hX' : Nat.shiftRight X (w * 2 ^ d) < 2 ^ (w * 2 ^ d) := by
          change X >>> (w * 2 ^ d) < _
          rw [Nat.shiftRight_eq_div_pow]
          apply Nat.div_lt_of_lt_mul
          rw [← pow_add, ← Nat.mul_add, ← hpow]
          exact hX
        have ih := tableOK_sound w d _ (lo + 2 ^ d) _ hX' h.2 c hmem hge (by omega)
        have e : w * (c.1 - lo) = w * 2 ^ d + w * (c.1 - (lo + 2 ^ d)) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hsh : Nat.shiftRight X (w * 2 ^ d) = X / 2 ^ (w * 2 ^ d) :=
          Nat.shiftRight_eq_div_pow X _
        rw [hsh, Nat.div_div_eq_div_mul, ← pow_add, ← e] at ih
        exact ih
    · have : cs = [] := List.isEmpty_iff.mp hemp
      subst this
      simp at hc

end Sun46

/-! ## Module Composite -/

/-!
# Certificates of compositeness

For a value `v` and a certificate `f` the kernel checks that `v + 1` is not prime: either `f` is a
proper divisor of `v + 1`, or (`f = 0`) `2 ^ v` is not `1` modulo `v + 1`.
-/

namespace Sun46

open Nat

/-- The certificate `f` shows that `v + 1` is composite. -/
def compOK (v f : ℕ) : Bool :=
  bif Nat.beq f 0 then Nat.ble 2 v && !(Nat.beq (powMod 2 (v + 1) 1504 v) 1)
  else Nat.ble 2 f && (Nat.ble (f + 1) (v + 1) && Nat.beq ((v + 1) % f) 0)

theorem compOK_sound {v f : ℕ} (hv : v < 2 ^ 1504) (h : compOK v f = true) : ¬ (v + 1).Prime := by
  unfold compOK at h
  by_cases hf : f = 0
  · rw [beq_true_of_eq hf] at h
    simp only [Bool.cond_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h2, hne⟩ := h
    have hv2 : 2 ≤ v := Nat.le_of_ble_eq_true h2
    have hpm := powMod_eq 2 (v + 1) 1504 v hv
    refine not_prime_of_fermat (N := v + 1) (by omega) ?_
    rw [Nat.add_sub_cancel, ← hpm]
    intro h1
    rw [h1] at hne
    exact absurd hne (by decide)
  · rw [beq_false_of_ne hf] at h
    simp only [Bool.cond_false, Bool.and_eq_true] at h
    obtain ⟨h2, h3, h4⟩ := h
    have hf2 : 2 ≤ f := Nat.le_of_ble_eq_true h2
    have hfv : f + 1 ≤ v + 1 := Nat.le_of_ble_eq_true h3
    have hd : f ∣ v + 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h4)
    exact Nat.not_prime_of_dvd_of_lt hd hf2 (by omega)

end Sun46

/-! ## Module Data -/

/-! The 1752 values of `m` that occur for `n = 267497` with `m - 1` and `m + 1` both prime, each
with a certificate that `q m + 1` is composite. -/

namespace Sun46

set_option maxRecDepth 20000 in
/-- Pairs `(m, f)`: `f` is a proper factor of `q m + 1`, or `0` when `q m + 1` fails Fermat's test
to base `2`. Nothing here is trusted: the kernel checks each pair against the digits of `Kq`. -/
def certL : List (ℕ × ℕ) :=
  [(17292, 11), (18048, 5), (18120, 3), (18540, 3), (18912, 113), (19140, 3), (19212, 31),
   (19962, 3), (19992, 17), (20232, 313), (20640, 3), (21588, 5), (22110, 0), (22272, 3),
   (22740, 43), (23028, 17), (23040, 3), (23058, 62501), (23688, 3), (23742, 3), (23832, 17),
   (23910, 3), (24180, 3), (24372, 0), (24420, 3), (25032, 13), (25302, 3), (25470, 191),
   (25800, 0), (25848, 0), (26262, 5), (26700, 6679), (26712, 811), (26862, 191), (26880, 3),
   (26952, 3), (27282, 3), (27408, 3), (27480, 3), (27528, 3), (27540, 3), (27582, 63671),
   (27690, 13), (27750, 5), (27792, 3), (28182, 3), (28308, 7), (28350, 3), (28548, 3),
   (28620, 3), (28752, 19), (29130, 3), (29208, 3), (29388, 37), (29400, 0), (29568, 3),
   (29670, 3), (29760, 3), (29880, 0), (30012, 5), (30138, 5), (30270, 83), (30390, 1291),
   (30492, 7), (30558, 14639), (30840, 3), (30852, 7), (31080, 0), (31152, 3), (31248, 5),
   (31320, 17), (31392, 0), (31512, 11), (31542, 7), (31728, 0), (31848, 1327), (32028, 5),
   (32058, 3), (32298, 5), (32412, 73), (32532, 7), (32562, 7), (32718, 5), (32802, 23),
   (32832, 24953), (32910, 281), (32940, 163), (33072, 3), (33150, 5), (33288, 7681),
   (33330, 42569), (33348, 3), (33588, 0), (33600, 3), (33768, 5), (33828, 3), (34032, 0),
   (34128, 3), (34158, 3), (34212, 19), (34260, 7), (34368, 193), (34470, 14347), (34500, 19),
   (34512, 7), (34650, 3), (34758, 3), (34848, 7), (34962, 31), (35052, 17), (35082, 29),
   (35280, 1193), (35448, 149), (35508, 5), (35532, 7), (35592, 3), (35802, 11), (35838, 7),
   (36012, 5), (36108, 97), (36468, 7), (36528, 5), (36780, 0), (36792, 509), (36900, 0),
   (36930, 3), (37020, 3), (37200, 7), (37308, 13), (37338, 5), (37362, 3), (37548, 7),
   (37572, 59), (37590, 67), (37692, 0), (37782, 3), (37812, 0), (37992, 19), (38238, 5),
   (38328, 3), (38448, 3), (38568, 7), (38610, 307), (38652, 5), (38670, 13), (38712, 5),
   (38748, 5), (38922, 139), (39042, 19661), (39228, 3), (39240, 7), (39342, 5), (39372, 5),
   (39510, 3), (39828, 17), (39840, 16487), (40128, 3), (40152, 3), (40428, 7), (40638, 0),
   (40698, 3), (40848, 3), (41142, 3), (41202, 127), (41232, 3), (41388, 7), (41412, 11),
   (41520, 109), (41610, 5), (41760, 3739), (41850, 3), (41958, 3), (41982, 3), (42018, 19),
   (42072, 3), (42180, 1061), (42282, 83), (42408, 3), (42462, 3), (42570, 83), (42840, 3),
   (42900, 3), (43050, 13), (43320, 311), (43542, 0), (43578, 271), (43608, 7), (43650, 13),
   (43782, 19), (43788, 8623), (43890, 3), (43962, 3), (44028, 3), (44088, 7), (44130, 95443),
   (44202, 5), (44268, 11), (44280, 3), (44382, 7), (44532, 23), (44622, 3), (44772, 3),
   (45120, 991), (45138, 127), (45180, 3), (45318, 3), (45342, 7), (45588, 5), (45822, 3),
   (46050, 13), (46092, 3), (46272, 3), (46308, 29), (46350, 17), (46440, 23), (46590, 11),
   (46680, 0), (46770, 23), (46818, 7), (46830, 3), (47058, 5), (47148, 3), (47352, 149),
   (47388, 101), (47418, 3), (47658, 3), (47700, 7), (47712, 13), (47742, 0), (47778, 53),
   (47808, 3), (48120, 3), (48312, 0), (48408, 3), (48480, 0), (48540, 7), (48648, 5),
   (48678, 2843), (48732, 5), (48780, 3), (48858, 71), (48870, 23567), (48990, 0), (49032, 3),
   (49122, 3), (49170, 3), (49200, 7), (49278, 47), (49332, 23), (49368, 5), (49392, 0),
   (49410, 3), (49530, 11), (49548, 3), (49668, 3), (49740, 5), (49788, 3), (49920, 0),
   (49938, 3), (49992, 7), (50022, 3), (50052, 7), (50130, 0), (50460, 37), (50550, 0),
   (50592, 3), (50892, 0), (50970, 5), (51060, 7), (51132, 167), (51198, 7), (51240, 5),
   (51348, 149), (51420, 6473), (51438, 3), (51480, 0), (51720, 3), (51768, 3), (51828, 19),
   (51972, 3), (52068, 1129), (52182, 23), (52290, 3), (52362, 5), (52710, 509), (52860, 127),
   (52902, 3), (53088, 3), (53148, 0), (53172, 3), (53232, 3), (53268, 7), (53280, 3),
   (53550, 3), (53592, 7), (53610, 3), (53718, 17), (53898, 3), (54012, 3), (54402, 7),
   (54420, 7), (54498, 3), (54540, 11), (54582, 37), (54630, 281), (54918, 19), (55218, 83),
   (55332, 0), (55440, 7), (55620, 199), (55632, 97), (55662, 5), (55818, 3), (55902, 7),
   (55932, 37), (56040, 3), (56100, 3), (56208, 7), (56238, 29), (56268, 73), (56478, 3),
   (56502, 3), (56532, 11), (56598, 0), (56712, 7), (56808, 2971), (56892, 5), (56910, 3),
   (56922, 3), (57192, 53), (57222, 3), (57270, 5), (57330, 19), (57348, 3), (57528, 0),
   (57558, 5), (57792, 5), (57900, 263), (58110, 0), (58152, 3), (58170, 0), (58230, 3),
   (58368, 5), (58392, 3), (58440, 0), (58452, 7), (58602, 0), (58788, 0), (58908, 79),
   (59010, 33751), (59022, 5), (59052, 3), (59208, 7), (59220, 0), (59358, 139), (59418, 0),
   (59442, 3), (59472, 61), (59628, 3), (59670, 2447), (60090, 283), (60102, 3), (60168, 7),
   (60258, 11), (60648, 0), (60660, 3), (60762, 3), (60888, 7), (60900, 3), (60918, 0),
   (61152, 7), (61332, 0), (61380, 3), (61470, 3), (61560, 3), (61980, 3), (62130, 34703),
   (62142, 7), (62190, 113), (62298, 2297), (62928, 59107), (62970, 31), (62982, 0), (62988, 3),
   (63030, 7), (63198, 5), (63312, 3), (63390, 3), (63420, 3), (63588, 3), (63600, 7),
   (63648, 0), (63690, 3), (63840, 23), (64152, 307), (64188, 3), (64302, 3001), (64452, 0),
   (64578, 3), (64662, 0), (64782, 269), (64878, 3), (64920, 41), (65028, 7), (65100, 3),
   (65172, 7), (65268, 97), (65448, 3), (65520, 5), (65538, 43), (65580, 3), (65700, 7),
   (65718, 17), (65730, 3), (65838, 5), (65928, 3), (65982, 3), (66108, 3), (66360, 3),
   (66570, 5), (66750, 13), (66852, 11), (66948, 47), (67140, 3), (67188, 241), (67212, 3),
   (67218, 3), (67272, 0), (67410, 11), (67428, 0), (67578, 7), (67758, 3), (67932, 3),
   (68112, 3), (68208, 3), (68280, 17), (68448, 3), (68490, 47), (68712, 3), (68820, 3),
   (68880, 29), (68898, 5), (69030, 61), (69150, 109), (69192, 3), (69258, 7), (69402, 0),
   (69492, 0), (69498, 3), (69738, 11), (69762, 7), (69828, 137), (69858, 19), (69930, 79),
   (70002, 5), (70122, 11), (70140, 5), (70182, 2069), (70200, 3), (70380, 3), (70458, 19),
   (70488, 47), (70572, 0), (70620, 3), (70842, 3), (70878, 3), (70920, 3), (70950, 5),
   (70980, 3), (70998, 5), (71262, 53), (71328, 0), (71340, 3), (71388, 3), (71412, 19),
   (71472, 3), (71550, 12211), (71712, 29), (71808, 23041), (71880, 3), (72090, 3), (72102, 19),
   (72168, 3), (72222, 3), (72228, 3), (72252, 1609), (72270, 151), (72468, 3), (72648, 3),
   (72672, 3), (72870, 233), (73038, 3), (73062, 3), (73362, 587), (73608, 71), (73680, 73),
   (73848, 3), (74100, 41), (74160, 17), (74202, 3), (74382, 17), (74412, 0), (74508, 5),
   (74610, 3), (74718, 13), (74730, 3), (74760, 3), (75012, 3), (75168, 3), (75210, 5),
   (75390, 0), (75402, 17), (75540, 3), (75618, 3), (75708, 3), (75990, 0), (76002, 3),
   (76080, 3), (76158, 3), (76260, 7), (76368, 7), (76422, 23), (76542, 3), (76650, 3),
   (76830, 0), (76872, 7), (76962, 3), (77238, 0), (77262, 47), (77268, 3), (77418, 5),
   (77478, 103), (77490, 5), (77550, 3), (77688, 5), (77712, 3), (78138, 43133), (78192, 3),
   (78438, 5), (78510, 11), (78540, 3), (78570, 3), (78780, 3), (78888, 3), (78978, 5),
   (79152, 229), (79230, 19), (79398, 37), (79560, 137), (79632, 3), (79692, 3), (79698, 3),
   (79812, 11), (79842, 137), (79902, 11), (79998, 211), (80148, 19), (80208, 3), (80232, 3),
   (80448, 3), (80472, 0), (80490, 5), (80628, 0), (80670, 5), (80682, 47), (80748, 3),
   (80778, 523), (80832, 5), (80910, 3), (81018, 3), (81042, 5), (81048, 5), (81198, 7),
   (81282, 3), (81372, 0), (81552, 0), (81648, 83), (81702, 5), (81900, 13), (81930, 3),
   (81972, 5), (82008, 3), (82038, 3), (82140, 11), (82218, 0), (82350, 19), (82470, 3),
   (82530, 3), (82560, 0), (82722, 3), (82728, 7), (82758, 5), (82812, 3), (82890, 3),
   (83220, 41), (83232, 5), (83268, 3), (83340, 7), (83400, 4231), (83562, 11), (83640, 19),
   (83718, 37), (84060, 3), (84180, 3), (84222, 3), (84318, 3), (84348, 13), (84390, 11),
   (84522, 11), (84630, 3), (84810, 3049), (84858, 0), (84870, 3), (84978, 0), (85092, 3),
   (85200, 5), (85332, 13), (85362, 0), (85428, 3), (85452, 1153), (85620, 0), (85668, 17),
   (85818, 1627), (85830, 7), (85932, 7), (86028, 2423), (86112, 11), (86292, 5), (86352, 3),
   (86370, 0), (86532, 5), (86628, 1223), (86928, 3), (87012, 17), (87120, 139), (87150, 23),
   (87180, 7), (87222, 13), (87252, 7), (87510, 3), (87540, 3), (87558, 67), (87588, 13),
   (87630, 8011), (87642, 3), (87720, 7), (87960, 19), (88002, 7), (88260, 733), (88338, 29),
   (88470, 5), (88590, 3), (88608, 5), (88662, 3), (88800, 3), (88812, 5), (88818, 7),
   (89070, 19), (89520, 3), (89562, 5), (89598, 5), (89658, 2309), (89670, 7), (89820, 541),
   (89898, 29), (90072, 3), (90198, 3), (90372, 5), (90402, 3), (90438, 257), (90528, 11),
   (90618, 11), (90678, 5), (90822, 0), (91080, 83), (91098, 421), (91128, 383), (91140, 0),
   (91152, 157), (91368, 3), (91458, 3), (91572, 3), (91812, 281), (91968, 3), (92178, 3),
   (92220, 0), (92382, 3), (92400, 3), (92460, 19), (92568, 11), (92640, 13), (92670, 0),
   (92682, 5), (92790, 13), (92958, 7), (93132, 3), (93240, 11), (93252, 3), (93282, 5),
   (93480, 7), (93492, 3), (93558, 3), (93702, 0), (93762, 3), (93810, 3), (93888, 5),
   (93912, 3), (94008, 0), (94152, 3), (94308, 0), (94350, 0), (94398, 5), (94440, 3),
   (94530, 2851), (94542, 3), (94560, 5), (94650, 3), (94848, 17), (94950, 3), (95088, 3),
   (95190, 5), (95232, 3), (95442, 0), (95790, 7), (95802, 2957), (95958, 5), (95988, 51481),
   (96180, 523), (96222, 0), (96330, 3), (96588, 3), (96738, 3), (96798, 0), (96822, 5),
   (97002, 13), (97158, 5), (97170, 23), (97302, 139), (97368, 17), (97380, 19), (97500, 1399),
   (97548, 5), (97578, 197), (97608, 2647), (97650, 5), (97788, 13), (97842, 3), (97848, 3),
   (97860, 3), (98010, 5), (98298, 5), (98322, 257), (98388, 59), (98562, 11), (98640, 227),
   (98712, 5), (98730, 23), (98808, 3769), (98868, 59), (98898, 0), (98910, 3), (98928, 7),
   (99132, 23), (99138, 31), (99258, 3), (99348, 37), (99528, 11), (99708, 5), (99720, 13),
   (99990, 3323), (100152, 41), (100362, 3), (100392, 7), (100518, 3), (100548, 281),
   (100800, 1181), (101112, 0), (101118, 7), (101160, 677), (101208, 3), (101280, 1931),
   (101502, 3), (101532, 3), (101748, 439), (101838, 3), (102000, 23), (102060, 13), (102078, 3),
   (102102, 5), (102198, 193), (102252, 521), (102300, 23), (102408, 3), (102678, 101),
   (102762, 52009), (102912, 1193), (102930, 4201), (103068, 17), (103092, 5), (103290, 3),
   (103392, 3), (103422, 71), (103812, 3), (103842, 2137), (103968, 61), (103980, 3),
   (103992, 11), (104088, 3), (104148, 0), (104232, 19), (104310, 7), (104382, 0), (104472, 3),
   (104550, 571), (104682, 3), (104760, 59), (104802, 241), (104850, 5), (105228, 69997),
   (105252, 0), (105360, 83), (105528, 16787), (105768, 3), (106032, 37), (106122, 3),
   (106188, 3), (106218, 293), (106278, 7), (106320, 0), (106452, 617), (106542, 11),
   (106620, 61), (106662, 17), (106752, 449), (106782, 11), (106860, 41), (107070, 23),
   (107100, 3), (107508, 7), (107718, 3), (107838, 5), (108012, 487), (108108, 19), (108192, 7),
   (108288, 211), (108378, 3), (108462, 31), (108498, 31), (108708, 97), (108792, 3),
   (108882, 3), (108948, 11), (108960, 1997), (109140, 3), (109170, 5), (109200, 3),
   (109452, 2113), (109470, 0), (109620, 467), (109662, 3), (109830, 3), (109842, 3),
   (109848, 0), (110322, 137), (110478, 0), (110568, 5), (110730, 0), (110820, 89), (110880, 11),
   (110922, 587), (111030, 0), (111120, 5), (111270, 43), (111492, 3), (111732, 23),
   (111780, 11), (111870, 3), (112068, 0), (112248, 5), (112290, 5), (112338, 0), (112362, 5),
   (112572, 83), (112602, 0), (112920, 7), (113022, 0), (113040, 0), (113082, 3), (113148, 673),
   (113160, 0), (113172, 37), (113328, 443), (113358, 3), (113382, 53), (113538, 13),
   (113622, 3), (113718, 3), (113760, 3), (113778, 23), (114042, 3), (114198, 67), (114600, 3),
   (114642, 3), (114660, 3), (114690, 3), (115020, 8521), (115152, 0), (115302, 151),
   (115320, 5), (115362, 7), (115470, 3), (115602, 11), (115770, 7), (115782, 263), (115860, 5),
   (115878, 3), (115902, 0), (115932, 3), (115980, 0), (116100, 7), (116190, 3), (116532, 7),
   (116688, 3), (116790, 5), (116928, 7), (117042, 37), (117192, 5), (117240, 0), (117330, 3),
   (117372, 30469), (117498, 23), (117540, 5), (117672, 251), (117702, 7), (117810, 13),
   (117840, 131), (117882, 3), (117978, 7), (117990, 53), (118170, 0), (118212, 3), (118248, 3),
   (118620, 0), (118800, 0), (118902, 3), (119088, 3), (119100, 71), (119130, 5), (119292, 3),
   (119418, 139), (119550, 13), (119658, 0), (119688, 3), (119700, 0), (119772, 3), (119850, 3),
   (119922, 5), (119982, 7), (120048, 3), (120078, 3), (120690, 179), (120738, 5), (120918, 3),
   (120942, 23), (121020, 3), (121062, 11), (121170, 167), (121350, 13), (121368, 3),
   (121440, 3), (121578, 0), (121608, 3), (121632, 3), (121788, 7), (121950, 11), (122028, 11),
   (122040, 5), (122052, 13), (122148, 3), (122202, 3), (122208, 97), (122322, 83), (122388, 5),
   (122400, 137), (122502, 7), (122610, 7), (122652, 7), (122742, 16097), (122868, 3),
   (123378, 29), (123492, 7), (123552, 61), (123582, 0), (123732, 19), (124122, 67),
   (124182, 331), (124248, 7), (124338, 3), (124350, 3), (124428, 3), (124542, 0), (124770, 113),
   (124782, 0), (124908, 5), (124980, 17), (125118, 3), (125220, 37), (125508, 3), (125640, 137),
   (125928, 3), (126012, 3), (126228, 29), (126492, 7), (126612, 3), (126858, 3), (127032, 3),
   (127080, 0), (127218, 3), (127248, 3), (127290, 7), (127608, 0), (127680, 0), (127710, 3),
   (127818, 5), (128112, 13), (128238, 7), (128340, 3), (128412, 3), (128520, 2999), (128550, 5),
   (128658, 3), (128748, 3), (128832, 3), (128940, 3), (128970, 709), (128982, 3), (129120, 3),
   (129222, 3), (129402, 3), (129498, 3), (129528, 3), (129588, 5), (129630, 197), (129918, 11),
   (130200, 211), (130260, 5), (130368, 547), (130410, 13), (130620, 3), (130632, 3),
   (131010, 3), (131112, 17), (131250, 113), (131448, 0), (131478, 7), (131640, 1811),
   (131712, 3), (131892, 5), (131940, 3), (132048, 7), (132330, 2539), (132438, 31), (132528, 5),
   (132708, 3), (132750, 19), (132762, 3), (132858, 61), (132948, 5), (133320, 3), (133350, 5),
   (133632, 761), (133812, 3), (133980, 25147), (134088, 17), (134340, 0), (134400, 3),
   (134592, 3), (135018, 3), (135210, 3), (135282, 3), (135348, 19), (135432, 17), (135462, 3),
   (135468, 13), (135600, 7), (135648, 3), (135720, 7), (135912, 7), (135978, 3), (136068, 0),
   (136482, 7), (136602, 13), (136692, 5), (136752, 5), (136812, 7), (136860, 3), (136950, 79),
   (136992, 3), (137088, 3), (137340, 53), (137910, 0), (138078, 3), (138180, 3), (138240, 3),
   (138402, 41), (139122, 11), (139200, 293), (139302, 43), (139368, 0), (139458, 0),
   (139590, 3), (139662, 53), (139968, 3), (140070, 5), (140418, 3), (140550, 3), (140628, 5),
   (140682, 31), (140760, 31), (140838, 7), (140868, 5), (140892, 0), (141222, 23), (141498, 3),
   (141510, 9433), (141708, 3), (141768, 3), (141852, 7), (142158, 3), (142590, 0), (142608, 3),
   (142698, 7), (142788, 3), (142872, 3), (142980, 3), (143112, 23), (143568, 3), (143652, 3),
   (143832, 13), (143880, 3), (144072, 41), (144162, 17), (144168, 7), (144408, 3), (144480, 3),
   (144540, 13), (144888, 0), (145008, 11), (145512, 7), (145602, 3), (145680, 3), (145722, 11),
   (145758, 11), (145932, 5), (145968, 7), (146022, 5), (146058, 37), (146520, 1861),
   (146682, 3), (146892, 331), (147138, 3), (147228, 47), (147672, 3), (148062, 17), (148152, 0),
   (148200, 5), (148470, 3), (148668, 269), (148692, 1307), (148722, 7), (148860, 3),
   (148932, 3), (149100, 13), (149112, 11), (149160, 18749), (149418, 3), (149490, 5),
   (149520, 0), (149532, 3), (149562, 3), (149628, 3), (149712, 761), (149730, 5), (149838, 5),
   (150090, 3), (150222, 3), (150300, 5), (150378, 59), (150588, 3), (150768, 3), (150960, 3),
   (151008, 0), (151050, 2111), (151170, 3), (151380, 3), (151608, 919), (151848, 3),
   (151902, 3), (151938, 5), (151968, 3), (152028, 7), (152040, 3), (152418, 3), (152442, 59),
   (152460, 7), (152532, 13), (152640, 3), (152838, 421), (152898, 5), (152940, 3), (153072, 3),
   (153408, 0), (153510, 11329), (153522, 11), (153888, 3), (153912, 3), (153948, 0),
   (154080, 7), (154182, 37), (154212, 3), (154278, 13), (154572, 11), (154620, 29), (154668, 7),
   (154788, 5), (154872, 13), (155082, 3), (155382, 5), (155538, 3), (155580, 3), (156060, 29),
   (156228, 3), (156420, 3), (156492, 3), (156900, 5), (157050, 3), (157218, 5), (157272, 3),
   (157278, 3), (157428, 3), (157560, 3), (157932, 61), (158142, 53), (158232, 3), (158748, 5),
   (158760, 9421), (159168, 3), (159192, 3), (159570, 113), (159672, 0), (159792, 3),
   (159870, 19), (159978, 3), (160032, 11), (160080, 307), (160092, 3), (160620, 3), (160650, 5),
   (160710, 347), (160752, 3), (160878, 5), (160968, 3), (161340, 7), (161460, 83), (161640, 13),
   (161730, 3), (161880, 3), (161970, 5), (162288, 0), (162390, 3), (162528, 3), (162750, 233),
   (162822, 191), (162972, 3), (163020, 3539), (163128, 13), (163170, 97), (163308, 42967),
   (163410, 13), (163860, 7), (163980, 3), (163992, 0), (164232, 7), (164430, 47),
   (164448, 3529), (165000, 13), (165048, 179), (165312, 3), (165552, 51427), (165588, 5),
   (165702, 11), (165708, 3), (165720, 5), (166602, 3), (166668, 107), (166740, 0), (166842, 37),
   (166848, 3), (167118, 13), (167268, 3), (167340, 13), (167778, 3), (167862, 0), (168450, 29),
   (168600, 3), (168630, 3), (168900, 7), (169008, 7), (169068, 109), (169218, 7), (169242, 0),
   (169320, 0), (169752, 0), (170100, 5), (170352, 3), (170370, 5), (170760, 0), (171048, 3),
   (171162, 3), (171168, 41), (171252, 373), (171468, 157), (171540, 11), (171672, 7),
   (171762, 3), (172218, 7), (172440, 11), (172518, 3), (173358, 3), (173670, 31), (173742, 79),
   (173778, 3), (174048, 3), (174078, 5), (174330, 89), (174468, 97), (174570, 3),
   (174930, 31531), (174990, 137), (175068, 5), (175080, 3), (175392, 3), (175632, 3613),
   (175782, 0), (175962, 0), (176052, 3), (176088, 3), (176328, 2099), (176418, 5), (176460, 5),
   (176508, 17), (176550, 3), (176598, 61), (176712, 3), (177210, 0), (177432, 3),
   (177840, 2819), (177888, 3), (178038, 11), (178068, 17), (178092, 3), (178248, 3),
   (178260, 3), (178350, 5), (178440, 5), (178488, 5), (178560, 3), (178692, 31), (178818, 17),
   (178908, 3), (179580, 0), (179592, 13), (179688, 13), (179718, 11), (179820, 29), (179898, 3),
   (179952, 29), (180000, 1699), (180180, 7), (180240, 3), (180288, 0), (180540, 5), (180750, 3),
   (181062, 3), (181200, 19), (181302, 0), (181500, 3), (181608, 3), (181758, 67), (181788, 5),
   (181872, 7), (181890, 61), (182010, 727), (182028, 3), (182100, 3), (182340, 3), (182388, 3),
   (182472, 7), (182640, 3), (182658, 5939), (182712, 337), (182928, 31), (183090, 3),
   (183300, 3), (183438, 5), (183570, 2663), (183708, 3), (183762, 5), (183918, 3), (184188, 3),
   (184272, 941), (184608, 3), (184830, 199), (184968, 11), (185370, 5), (185532, 3),
   (185568, 17), (185748, 5), (185832, 3), (186228, 3), (186300, 3), (186480, 3), (186648, 17),
   (186708, 3), (186870, 0), (187068, 11), (187128, 1723), (187140, 3541), (187338, 0),
   (187632, 13), (187638, 0), (188832, 7), (188862, 31), (188940, 0), (189252, 3), (189348, 3),
   (189390, 3), (189798, 0), (189852, 9199), (190368, 11), (190710, 7), (190890, 5),
   (191142, 13), (191340, 5), (191448, 3), (191460, 53), (191508, 5), (191748, 14087),
   (191832, 0), (192192, 3), (192318, 5), (192462, 37), (192498, 131), (192582, 1451),
   (192612, 11), (192630, 7), (192888, 281), (193182, 107), (193380, 41), (193602, 86981),
   (193860, 59), (193872, 3), (193938, 3), (194868, 7), (195540, 3), (195732, 0), (195930, 3),
   (195972, 5), (196278, 5), (196500, 5), (196992, 7), (197160, 86077), (197340, 10529),
   (197370, 5), (197568, 3), (197598, 3), (197712, 3), (197892, 29), (197970, 11),
   (198258, 17911), (198348, 227), (198438, 3), (198828, 23), (198840, 3), (198900, 7),
   (199152, 3), (199488, 7), (199500, 3), (199740, 23), (199752, 0), (199932, 3), (200868, 5),
   (201120, 0), (201210, 3), (201402, 7), (201450, 29), (201498, 3), (201768, 3), (201822, 1453),
   (201828, 3), (202752, 3), (202878, 3), (202932, 7), (203208, 5), (203340, 3), (203382, 3),
   (203460, 3), (203772, 3), (203808, 3089), (203910, 0), (204300, 3), (204360, 3), (204600, 5),
   (204792, 13), (204858, 7), (205032, 0), (205212, 0), (205992, 3), (206250, 3), (206280, 3),
   (206412, 11), (206640, 3), (206820, 7), (206952, 3067), (207198, 53), (207240, 3),
   (207480, 3), (207522, 23), (207672, 3), (207720, 0), (207972, 23), (208002, 181), (208140, 3),
   (208392, 19), (208500, 3), (208512, 859), (208698, 5), (208932, 17), (208962, 1039),
   (208992, 5), (209202, 47), (209268, 3), (209358, 5), (209580, 3), (209622, 47), (209820, 13),
   (209928, 0), (210192, 3), (210318, 7), (210360, 7), (210600, 0), (210810, 29),
   (210912, 25243), (211152, 72101), (211500, 7), (211572, 239), (211662, 13), (211692, 0),
   (212208, 0), (212670, 131), (212868, 17), (213132, 53), (213360, 19), (213948, 5),
   (214008, 7), (214212, 7), (214482, 11), (214560, 5), (215352, 3), (215460, 13), (215688, 239),
   (216318, 3), (216552, 17), (216570, 11), (216648, 3), (216780, 11), (216900, 3), (217002, 3),
   (217200, 5), (217368, 3), (217560, 59), (217908, 3), (217980, 5), (218082, 0), (218460, 11),
   (218628, 857), (218718, 79), (218970, 3217), (218988, 5), (219312, 3), (219978, 73),
   (220512, 3), (220932, 13), (221070, 3), (221202, 7), (221952, 3), (222108, 0), (222150, 61),
   (222348, 3), (222840, 67), (222978, 3), (223008, 0), (223050, 11), (223218, 3), (223440, 0),
   (223548, 29), (223680, 17761), (223830, 3), (223920, 1847), (225162, 11), (225288, 3),
   (225348, 5), (225750, 7), (225768, 17), (226200, 29), (226380, 56611), (226452, 0),
   (226818, 7), (227232, 2621), (227472, 13), (227652, 23), (228420, 3), (228510, 7),
   (228618, 5), (228732, 11), (228882, 37), (228960, 13), (229248, 877), (229590, 0),
   (229752, 5), (229848, 1399), (229938, 3), (229962, 23), (230340, 17), (231000, 5),
   (231432, 3), (231462, 5), (231840, 5), (232080, 277), (232752, 7), (233160, 3), (233328, 19),
   (233550, 19), (233940, 3), (234192, 1609), (234318, 3), (234528, 5), (234540, 11),
   (234810, 11279), (234960, 7), (234978, 0), (235008, 29), (235308, 41), (235440, 3),
   (235812, 3), (236208, 37463), (236700, 47), (236880, 3), (236982, 97), (237072, 23),
   (237972, 3), (238158, 11), (238362, 13), (238728, 3), (240048, 3), (240258, 163),
   (240588, 23), (240882, 3), (241050, 3), (241260, 3), (241392, 7), (241512, 83), (241560, 0),
   (241920, 47), (242172, 7), (242448, 3), (243120, 3), (243402, 103), (243432, 3), (243672, 3),
   (243702, 3), (244158, 3), (244842, 3), (245172, 11), (245418, 3), (245520, 0), (245682, 17),
   (245850, 7), (245982, 5), (246708, 3), (247068, 5), (247392, 3), (247602, 3), (247692, 29),
   (247770, 0), (247812, 3), (247992, 3), (248640, 11), (248892, 5), (249540, 3), (249858, 29),
   (249972, 13), (250500, 7), (250752, 23), (250968, 61), (251178, 3), (251232, 3), (251262, 3),
   (251430, 29), (251610, 3), (251940, 3), (252828, 3), (253158, 13), (253368, 7), (253608, 3),
   (253680, 0), (254040, 29), (254208, 41), (254280, 7), (254490, 3), (254832, 5), (254928, 3),
   (255588, 3), (255972, 29), (256020, 3), (256032, 3), (256470, 2543), (256578, 0),
   (256800, 41), (257220, 3), (257400, 3), (257712, 61), (257988, 2203), (258108, 3),
   (258318, 97), (259620, 3), (260412, 1697), (261012, 3), (261432, 3), (261972, 5),
   (262152, 19), (262740, 7), (263400, 0), (263820, 11), (264168, 5), (264528, 3), (264600, 5),
   (264960, 7), (265512, 3), (266838, 3), (266898, 13), (267228, 37)]

/-- The values of `m` in the certificate list. -/
def mList : List ℕ := certL.map Prod.fst


end Sun46

/-! ## Module DigOK -/

/-!
# Certificates checked against the digits of a packed table

`digOK` walks the same halving tree as `tableOK`, but instead of comparing each digit with a
claimed value it checks a certificate that one more than the digit is composite.
-/

namespace Sun46

/-- `digOK w d X lo cs`: `X` holds `2 ^ d` digits in base `2 ^ w`, the positions `lo`,
`lo + 1`, ... of some larger number; check that for each `(m, f)` in `cs`, `f` shows that one more
than the digit in position `m` is composite. -/
def digOK (w : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, X, _, cs => cs.all fun c => compOK X c.2
  | d + 1, X, lo, cs =>
    bif cs.isEmpty then true
    else digOK w d (modP X (w * 2 ^ d)) lo (cs.filter fun c => Nat.blt c.1 (lo + 2 ^ d))
      && digOK w d (Nat.shiftRight X (w * 2 ^ d)) (lo + 2 ^ d)
        (cs.filter fun c => Nat.ble (lo + 2 ^ d) c.1)

theorem digOK_sound (w : ℕ) : ∀ (d X lo : ℕ) (cs : List (ℕ × ℕ)), X < 2 ^ (w * 2 ^ d) →
    digOK w d X lo cs = true → ∀ c ∈ cs, lo ≤ c.1 → c.1 < lo + 2 ^ d →
      compOK (X / 2 ^ (w * (c.1 - lo)) % 2 ^ w) c.2 = true
  | 0, X, lo, cs, hX, h, c, hc, h1, h2 => by
    have hc1 : c.1 = lo := by simp at h2; omega
    have hall := List.all_eq_true.mp h c hc
    have hXw : X < 2 ^ w := by simpa using hX
    rw [hc1, Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hXw]
    exact hall
  | d + 1, X, lo, cs, hX, h, c, hc, h1, h2 => by
    unfold digOK at h
    cases hemp : cs.isEmpty
    · rw [hemp] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rcases Nat.lt_or_ge c.1 (lo + 2 ^ d) with hlt | hge
      · have hmem : c ∈ cs.filter fun c => Nat.blt c.1 (lo + 2 ^ d) := by
          rw [List.mem_filter]
          exact ⟨hc, by simpa [Nat.blt_eq] using hlt⟩
        have hX' : modP X (w * 2 ^ d) < 2 ^ (w * 2 ^ d) := by
          rw [modP_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by norm_num))
        have ih := digOK_sound w d _ lo _ hX' h.1 c hmem h1 hlt
        rw [modP_eq, digit_mod] at ih
        · exact ih
        · have : c.1 - lo + 1 ≤ 2 ^ d := by omega
          calc w * (c.1 - lo) + w = w * (c.1 - lo + 1) := by ring
            _ ≤ w * 2 ^ d := Nat.mul_le_mul_left w this
      · have hmem : c ∈ cs.filter fun c => Nat.ble (lo + 2 ^ d) c.1 := by
          rw [List.mem_filter]
          exact ⟨hc, Nat.ble_eq_true_of_le hge⟩
        have hX' : Nat.shiftRight X (w * 2 ^ d) < 2 ^ (w * 2 ^ d) := by
          change X >>> (w * 2 ^ d) < _
          rw [Nat.shiftRight_eq_div_pow]
          apply Nat.div_lt_of_lt_mul
          rw [← pow_add, ← Nat.mul_add, ← hpow]
          exact hX
        have ih := digOK_sound w d _ (lo + 2 ^ d) _ hX' h.2 c hmem hge (by omega)
        have e : w * (c.1 - lo) = w * 2 ^ d + w * (c.1 - (lo + 2 ^ d)) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hsh : Nat.shiftRight X (w * 2 ^ d) = X / 2 ^ (w * 2 ^ d) :=
          Nat.shiftRight_eq_div_pow X _
        rw [hsh, Nat.div_div_eq_div_mul, ← pow_add, ← e] at ih
        exact ih
    · have : cs = [] := List.isEmpty_iff.mp hemp
      subst this
      simp at hc

end Sun46

/-! ## Module Number -/

/-!
# One number holding every strict partition number up to 267228

`Kq` is a single number of about `4 * 10 ^ 8` bits, defined by a computation the kernel can run:
the pentagonal number of `Sun46/Kronecker.lean` at `2 ^ 1504`, inverted modulo
`2 ^ (1504 * 267229)` by Newton's iteration, times the same pentagonal number at `2 ^ 3008`.

This file only defines it. The kernel evaluates three facts about it in `Check1.lean`,
`Check2.lean` and `Check3.lean`, and `Values.lean` draws the conclusion.
-/

namespace Sun46

/-- An inverse of the odd number `D` modulo `2 ^ L`, by Newton's iteration. Nothing is proved
about it: its output is checked. -/
def newton (D : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, L =>
    bif Nat.ble L 1 then 1
    else modP (newton D f ((L + 1) / 2) *
      (Nat.shiftLeft 1 L + 2 - modP (modP D L * newton D f ((L + 1) / 2)) L)) L

/-! ### The concrete numbers -/

/-- Bits per table entry. -/
def Wd : ℕ := 1504

/-- The largest index in the table. -/
def Nq : ℕ := 267228

theorem Wd_eq : Wd = 1504 := rfl

theorem Nq_eq : Nq = 267228 := rfl

/-- The `+` terms of the pentagonal series at `2 ^ Wd`. -/
noncomputable def PhiP : ℕ := pk expP Wd 9 0 422

/-- The `-` terms of the pentagonal series at `2 ^ Wd`. -/
noncomputable def PhiN : ℕ := shl (pk expN Wd 9 0 422) (Wd * expN 0)

/-- The `+` terms of the pentagonal series at `2 ^ (2 * Wd)`. -/
noncomputable def EP : ℕ := pk expP (2 * Wd) 9 0 299

/-- The `-` terms of the pentagonal series at `2 ^ (2 * Wd)`. -/
noncomputable def EN : ℕ := shl (pk expN (2 * Wd) 9 0 299) (2 * Wd * expN 0)

/-- An inverse of the pentagonal number modulo `2 ^ (Wd * (Nq + 1))`. -/
noncomputable def INVq : ℕ :=
  newton (modP (PhiP + (Nat.shiftLeft 1 (Wd * (Nq + 1)) - modP PhiN (Wd * (Nq + 1))))
    (Wd * (Nq + 1))) 40 (Wd * (Nq + 1))

/-- The packed table of `q`. -/
noncomputable def Kq : ℕ :=
  modP (modP (EP + (Nat.shiftLeft 1 (Wd * (Nq + 1)) - modP EN (Wd * (Nq + 1))))
    (Wd * (Nq + 1)) * INVq) (Wd * (Nq + 1))

end Sun46

/-! ## Module Check1 -/

/-!
# First kernel check: the pentagonal number is invertible

About 4 GB of memory. The three checks are in three files because, as three theorems of one
file, they ran out of 15 GB: the memory of one was not given back before the next began.

The statements are equations between the numbers themselves, with no definition wrapped around
them. A later proof that had to unfold such a wrapper to reach `Nat.beq` would make the kernel
run the whole computation again.

The imports other than `Number` are not used. They are here so that `lake build` finishes the
other memory-heavy files before it starts this one. `Check2` and `Check3` import this file for
the same reason.
-/

namespace Sun46

/-- `INVq` is an inverse of the pentagonal number modulo `2 ^ (Wd * (Nq + 1))`. -/
theorem chk1 :
    modP (INVq * PhiP) (Wd * (Nq + 1)) = modP (INVq * PhiN + 1) (Wd * (Nq + 1)) := by
  decide +kernel

end Sun46

/-! ## Module Check2 -/

/-!
# Second kernel check: `Kq` satisfies the identity

About 6 GB of memory. See `Check1.lean` for why this is a file of its own.
-/

namespace Sun46

/-- `Kq` times the pentagonal number at `2 ^ Wd` is the pentagonal number at `2 ^ (2 * Wd)`. -/
theorem chk2 :
    modP (Kq * PhiP + EN) (Wd * (Nq + 1)) = modP (Kq * PhiN + EP) (Wd * (Nq + 1)) := by
  decide +kernel

end Sun46

/-! ## Module Check3 -/

/-!
# Third kernel check: the certificates hold for the digits of `Kq`
-/

namespace Sun46

/-- For every pair `(m, f)` of `certL`, `f` shows that one more than digit `m` of `Kq` in base
`2 ^ Wd` is composite. -/
theorem chk3 : digOK Wd 19 Kq 0 certL = true := by decide +kernel

end Sun46

/-! ## Module Values -/

/-!
# The strict partition numbers, checked by the kernel

`Kq` (`Number.lean`) is a single number of about `4 * 10 ^ 8` bits. The kernel has computed it,
checked the identity of `Sun46/Kronecker.lean` with two multiplications (`Check1.lean`,
`Check2.lean`), and checked a compositeness certificate against `1752` of its base `2 ^ 1504` digits
(`Check3.lean`).
Together with the size bound of `Bound.lean` this proves that the digit of `Kq` in position `a` is
`q a` for every `a ≤ 267228`, and so that every certificate holds for the true `q`.
-/

namespace Sun46

open Finset

/-- The algebra: if `K` satisfies the identity modulo `2 ^ L` and the pentagonal number is
invertible, then `K` is the packed table of `q`. -/
theorem kron_solve (W N L J J2 PhiP PhiN EP EN INV K : ℕ) (hL : L = W * (N + 1))
    (hJ : N < gNeg J) (hJ2 : N / 2 < gNeg J2)
    (hPhiP : PhiP = ∑ j ∈ range J, (2 ^ W) ^ expP j)
    (hPhiN : PhiN = ∑ j ∈ range J, (2 ^ W) ^ expN j)
    (hEP : EP = ∑ j ∈ range J2, ((2 ^ W) ^ 2) ^ expP j)
    (hEN : EN = ∑ j ∈ range J2, ((2 ^ W) ^ 2) ^ expN j)
    (h1 : (INV * PhiP) % 2 ^ L = (INV * PhiN + 1) % 2 ^ L)
    (h2 : (K * PhiP + EN) % 2 ^ L = (K * PhiN + EP) % 2 ^ L)
    (hK : K < 2 ^ L) (hq : ∀ a, a ≤ N → q a < 2 ^ W) :
    K = ∑ a ∈ range (N + 1), q a * (2 ^ W) ^ a := by
  have hM : 2 ^ L = (2 ^ W) ^ (N + 1) := by rw [hL, pow_mul]
  generalize 2 ^ L = M at hM h1 h2 hK
  generalize 2 ^ W = B at hM hPhiP hPhiN hEP hEN hq ⊢
  have c1 : (INV : ZMod M) * ((PhiP : ZMod M) - (PhiN : ZMod M)) = 1 := by
    have e : ((INV * PhiP : ℕ) : ZMod M) = ((INV * PhiN + 1 : ℕ) : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
    push_cast at e
    linear_combination e
  have c2 : (K : ZMod M) * ((PhiP : ZMod M) - (PhiN : ZMod M)) = (EP : ZMod M) - (EN : ZMod M) := by
    have e : ((K * PhiP + EN : ℕ) : ZMod M) = ((K * PhiN + EP : ℕ) : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2
    push_cast at e
    linear_combination e
  have c3 : ((∑ a ∈ range (N + 1), q a * B ^ a : ℕ) : ZMod M) *
      ((PhiP : ZMod M) - (PhiN : ZMod M)) = (EP : ZMod M) - (EN : ZMod M) := by
    have k := kron_identity B N M J J2 hM hJ hJ2
    have k2 := pent_sum_cast M (B ^ 2) J2
    rw [Nat.cast_pow] at k2
    rw [pent_sum_cast M B J, k2, ← hPhiP, ← hPhiN, ← hEP, ← hEN] at k
    rw [← k]
    push_cast
    rfl
  have c4 : (K : ZMod M) = ((∑ a ∈ range (N + 1), q a * B ^ a : ℕ) : ZMod M) := by
    calc (K : ZMod M) = (K : ZMod M) * ((INV : ZMod M) * ((PhiP : ZMod M) - (PhiN : ZMod M))) := by
          rw [c1, mul_one]
      _ = (INV : ZMod M) * ((K : ZMod M) * ((PhiP : ZMod M) - (PhiN : ZMod M))) := by ring
      _ = (INV : ZMod M) * (((∑ a ∈ range (N + 1), q a * B ^ a : ℕ) : ZMod M) *
            ((PhiP : ZMod M) - (PhiN : ZMod M))) := by rw [c2, c3]
      _ = ((∑ a ∈ range (N + 1), q a * B ^ a : ℕ) : ZMod M) *
            ((INV : ZMod M) * ((PhiP : ZMod M) - (PhiN : ZMod M))) := by ring
      _ = ((∑ a ∈ range (N + 1), q a * B ^ a : ℕ) : ZMod M) := by rw [c1, mul_one]
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp c4
  have hS : ∑ a ∈ range (N + 1), q a * B ^ a < M := by
    rw [hM]
    exact sum_lt_pow B q (N + 1) fun a ha => hq a (by omega)
  rwa [Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt hS] at hmod

/-! ### Small generic facts

They are stated with variables so that, later, nothing has to be unfolded when the variables are
replaced by the large concrete numbers. -/

theorem modP_lt (x L : ℕ) : modP x L < 2 ^ L := by
  rw [modP_eq]
  exact Nat.mod_lt _ (Nat.pow_pos (by norm_num))

/-- `pk_eq` from position `0` when `g 0 = 0`. -/
theorem pk_eq_zero (g : ℕ → ℕ) (hg : Monotone g) (w f cnt : ℕ) (h0 : g 0 = 0)
    (hc : cnt ≤ 2 ^ f) : pk g w f 0 cnt = ∑ i ∈ range cnt, 2 ^ (w * g i) := by
  have h := pk_eq g hg w f 0 cnt hc
  rw [h0, Nat.mul_zero, pow_zero, Nat.mul_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.zero_add]

/-- `pk_eq` from position `0`, with the shift. -/
theorem pk_shl_eq (g : ℕ → ℕ) (hg : Monotone g) (w f cnt : ℕ) (hc : cnt ≤ 2 ^ f) :
    shl (pk g w f 0 cnt) (w * g 0) = ∑ i ∈ range cnt, 2 ^ (w * g i) := by
  rw [shl_eq, pk_eq g hg w f 0 cnt hc]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.zero_add]

theorem two_pow_mul_le (w a b : ℕ) (h : a ≤ b) : 2 ^ (w * a) ≤ 2 ^ (w * b) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left w h)

theorem one_lt_two_pow' (w : ℕ) (h : w ≠ 0) : 1 < 2 ^ w := Nat.one_lt_two_pow h

/-! ### What the checks give -/

theorem certL_le : (certL.all fun c => Nat.ble c.1 Nq) = true := by decide +kernel

theorem expP_zero : expP 0 = 0 := by decide

theorem PhiP_eq : PhiP = ∑ j ∈ range 422, (2 ^ Wd) ^ expP j := by
  rw [PhiP, pk_eq_zero expP expP_mono Wd 9 422 expP_zero (by norm_num)]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_mul]

theorem PhiN_eq : PhiN = ∑ j ∈ range 422, (2 ^ Wd) ^ expN j := by
  rw [PhiN, pk_shl_eq expN expN_mono Wd 9 422 (by norm_num)]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_mul]

theorem EP_eq : EP = ∑ j ∈ range 299, ((2 ^ Wd) ^ 2) ^ expP j := by
  rw [EP, pk_eq_zero expP expP_mono (2 * Wd) 9 299 expP_zero (by norm_num)]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.mul_comm 2 Wd, pow_mul, pow_mul]

theorem EN_eq : EN = ∑ j ∈ range 299, ((2 ^ Wd) ^ 2) ^ expN j := by
  rw [EN, pk_shl_eq expN expN_mono (2 * Wd) 9 299 (by norm_num)]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.mul_comm 2 Wd, pow_mul, pow_mul]

theorem Kq_lt : Kq < 2 ^ (Wd * (Nq + 1)) := by
  rw [Kq]
  exact modP_lt _ _

theorem q_lt_Wd (a : ℕ) (ha : a ≤ Nq) : q a < 2 ^ Wd := by
  rw [Nq_eq] at ha
  rw [Wd_eq]
  exact q_lt a ha

/-- `Kq` is the packed table of `q`. -/
theorem Kq_eq : Kq = ∑ a ∈ range (Nq + 1), q a * (2 ^ Wd) ^ a := by
  have e1 := chk1
  have e2 := chk2
  rw [modP_eq, modP_eq] at e1 e2
  exact kron_solve Wd Nq (Wd * (Nq + 1)) 422 299 PhiP PhiN EP EN INVq Kq rfl (by decide)
    (by decide) PhiP_eq PhiN_eq EP_eq EN_eq e1 e2 Kq_lt q_lt_Wd

/-- Each certificate in `certL` holds for the true value of `q`. -/
theorem q_comp : ∀ c ∈ certL, compOK (q c.1) c.2 = true := by
  intro c hc
  have h3 := chk3
  have hle : c.1 ≤ Nq := Nat.le_of_ble_eq_true (List.all_eq_true.mp certL_le c hc)
  have hNq : Nq + 1 ≤ 2 ^ 19 := by decide
  have hK' : Kq < 2 ^ (Wd * 2 ^ 19) := lt_of_lt_of_le Kq_lt (two_pow_mul_le Wd _ _ hNq)
  have hd := digOK_sound Wd 19 Kq 0 certL hK' h3 c hc (Nat.zero_le _)
    (by simp only [Nat.zero_add]; omega)
  simp only [Nat.sub_zero] at hd
  rw [pow_mul, Kq_eq] at hd
  rwa [digit_sum (2 ^ Wd) (one_lt_two_pow' Wd (by decide)) q (Nq + 1) c.1
    (fun a ha => q_lt_Wd a (by omega)) (by omega)] at hd

end Sun46

/-! ## Module Sweep -/

/-!
# Checking every `k`

For a fixed `n`, `rangeP n S a c` checks each `k` in `[a, a + c)` together with `n - k`: either `φ(n - k)` is not
divisible by `4`, or `m - 1` or `m + 1` fails the `gcd` test, or bit `m` of `S` is set, where
`m = φ(k) + φ(n - k)/4`. With `S = bitsOf L` this says that every `m` that could matter lies
in the list `L`.
-/

namespace Sun46

open Nat

/-- The number with a `1` in each binary position listed. -/
def bitsOf (L : List ℕ) : ℕ := L.foldl (fun acc m => acc ||| 1 <<< m) 0

theorem testBit_foldl (m : ℕ) : ∀ (L : List ℕ) (acc : ℕ),
    (L.foldl (fun acc m => acc ||| 1 <<< m) acc).testBit m = true → acc.testBit m = true ∨ m ∈ L
  | [], acc, h => Or.inl h
  | x :: xs, acc, h => by
    rcases testBit_foldl m xs _ h with h' | h'
    · rw [Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow] at h'
      rcases Bool.or_eq_true_iff.mp h' with h'' | h''
      · exact Or.inl h''
      · exact Or.inr (by simp [of_decide_eq_true h''])
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem mem_of_testBit_bitsOf {L : List ℕ} {m : ℕ} (h : (bitsOf L).testBit m = true) : m ∈ L := by
  rcases testBit_foldl m L 0 h with h' | h'
  · simp at h'
  · exact h'

/-- Bit `m` of `S`, written with kernel-friendly primitives. -/
def bitAt (S m : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight S m) 1) 1

theorem bitAt_eq (S m : ℕ) : bitAt S m = S.testBit m := by
  have h1 : Nat.land (Nat.shiftRight S m) 1 = (S >>> m) % 2 := Nat.and_one_is_mod _
  have h2 : S.testBit m = decide ((S >>> m) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rw [bitAt, h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (S >>> m) with h | h <;> rw [h] <;> rfl

/-- The check for one value of `m`. -/
def stepM (S m : ℕ) : Bool :=
  bif Nat.ble 600 m then
    bif Nat.beq (Nat.gcd (m - 1) P) 1 then
      bif Nat.beq (Nat.gcd (m + 1) P) 1 then bitAt S m else true
    else true
  else false

/-- The check given `a = φ(k)` and `e = φ(n - k)`. -/
def stepE (S a e : ℕ) : Bool :=
  bif Nat.beq (e % 4) 0 then stepM S (a + e / 4) else true

/-! ### A faster totient

`phiA` follows `phiAux`, but finds a prime factor by first testing whole blocks of ten primes
with one `gcd`, and it is written with recursors, which the kernel evaluates directly. -/

/-- `firstDiv`, written with `List.rec`. -/
noncomputable def fdL (k : ℕ) (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ r => bif Nat.beq (k % p) 0 then p else r) L

theorem fdL_eq (k : ℕ) : ∀ L : List ℕ, fdL k L = firstDiv k L
  | [] => rfl
  | p :: ps => by
    show (bif Nat.beq (k % p) 0 then p else fdL k ps) = firstDiv k (p :: ps)
    rw [fdL_eq k ps]
    rfl

/-- The first prime found dividing `k`, testing each block `(c, b)` (with `c` the product of
`b`) by one `gcd` first; `0` if there is none. -/
noncomputable def fdB (k : ℕ) (BL : List (ℕ × List ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun cb _ r =>
    bif Nat.beq (Nat.gcd k cb.1) 1 then r
    else bif Nat.beq (fdL k cb.2) 0 then r else fdL k cb.2) BL

theorem fdB_spec (k : ℕ) : ∀ BL : List (ℕ × List ℕ),
    (∀ cb ∈ BL, cb.1 = cb.2.prod ∧ ∀ p ∈ cb.2, 2 ≤ p) →
    (fdB k BL = 0 ∧ ∀ cb ∈ BL, ∀ p ∈ cb.2, ¬ p ∣ k) ∨
      (∃ cb ∈ BL, fdB k BL ∈ cb.2 ∧ fdB k BL ∣ k)
  | [], _ => Or.inl ⟨rfl, by simp⟩
  | cb :: rest, h => by
    have hfd : fdB k (cb :: rest) = bif Nat.beq (Nat.gcd k cb.1) 1 then fdB k rest
        else bif Nat.beq (fdL k cb.2) 0 then fdB k rest else fdL k cb.2 := rfl
    have ih := fdB_spec k rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hc, h2⟩ := h cb List.mem_cons_self
    have hpos : ∀ p ∈ cb.2, p ≠ 0 := fun p hp => by have := h2 p hp; omega
    have skip : (∀ p ∈ cb.2, ¬ p ∣ k) →
        (fdB k rest = 0 ∧ ∀ y ∈ cb :: rest, ∀ p ∈ y.2, ¬ p ∣ k) ∨
          (∃ y ∈ cb :: rest, fdB k rest ∈ y.2 ∧ fdB k rest ∣ k) := by
      intro hn
      rcases ih with ⟨h0, hn'⟩ | ⟨cb', hm, hm', hdv⟩
      · left
        refine ⟨h0, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hn
        · exact hn' x hx'
      · right
        exact ⟨cb', List.mem_cons_of_mem _ hm, hm', hdv⟩
    rw [hfd]
    by_cases hg : Nat.gcd k cb.1 = 1
    · have hn : ∀ p ∈ cb.2, ¬ p ∣ k := fun p hp hpk => by
        have hpc : p ∣ cb.1 := by rw [hc]; exact List.dvd_prod hp
        have hd : p ∣ Nat.gcd k cb.1 := Nat.dvd_gcd hpk hpc
        rw [hg] at hd
        have h1 := Nat.le_of_dvd Nat.one_pos hd
        have h2' := h2 p hp
        omega
      simp only [beq_true_of_eq hg, Bool.cond_true]
      exact skip hn
    · simp only [beq_false_of_ne hg, Bool.cond_false]
      rw [fdL_eq]
      rcases firstDiv_spec k cb.2 hpos with ⟨h0, hn⟩ | ⟨hm, hdv⟩
      · simp only [beq_true_of_eq h0, Bool.cond_true]
        exact skip hn
      · have hne : firstDiv k cb.2 ≠ 0 := hpos _ hm
        simp only [beq_false_of_ne hne, Bool.cond_false]
        exact Or.inr ⟨cb, List.mem_cons_self, hm, hdv⟩

/-- The primes below `521` in blocks of ten, each with its product. -/
def blks : List (ℕ × List ℕ) :=
  [
   (6469693230, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
   (86239147714071593, [31, 37, 41, 43, 47, 53, 59, 61, 67, 71]),
   (56654851076662550441, [73, 79, 83, 89, 97, 101, 103, 107, 109, 113]),
   (5270155514831604903329, [127, 131, 137, 139, 149, 151, 157, 163, 167, 173]),
   (114522347728444637273689, [179, 181, 191, 193, 197, 199, 211, 223, 227, 229]),
   (1291936349867163161077661, [233, 239, 241, 251, 257, 263, 269, 271, 277, 281]),
   (10611315235998118303998043, [283, 293, 307, 311, 313, 317, 331, 337, 347, 349]),
   (63780779498349701945026553, [353, 359, 367, 373, 379, 383, 389, 397, 401, 409]),
   (280397404498630450658992271, [419, 421, 431, 433, 439, 443, 449, 457, 461, 463]),
   (6833593804393282313, [467, 479, 487, 491, 499, 503, 509])]

theorem blks_ok : ∀ cb ∈ blks, cb.1 = cb.2.prod ∧ ∀ p ∈ cb.2, 2 ≤ p := by decide +kernel

theorem blks_flat : blks.flatMap Prod.snd = smallPrimes := by decide +kernel

theorem fdS_spec (k : ℕ) : (fdB k blks = 0 ∧ ∀ p ∈ smallPrimes, ¬ p ∣ k) ∨
    (fdB k blks ∈ smallPrimes ∧ fdB k blks ∣ k) := by
  have hmem : ∀ p, p ∈ smallPrimes ↔ ∃ cb ∈ blks, p ∈ cb.2 := by
    intro p
    rw [← blks_flat, List.mem_flatMap]
  rcases fdB_spec k blks blks_ok with ⟨h0, hn⟩ | ⟨cb, hcb, hm, hdv⟩
  · left
    refine ⟨h0, fun p hp => ?_⟩
    obtain ⟨cb, hcb, hp'⟩ := (hmem p).mp hp
    exact hn cb hcb p hp'
  · exact Or.inr ⟨(hmem _).mpr ⟨cb, hcb, hm⟩, hdv⟩

/-- Euler's totient for arguments below `521 ^ 2`; the first argument bounds the steps. -/
noncomputable def phiA (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih k =>
    bif Nat.ble k 1 then 1
    else bif Nat.beq (Nat.gcd k P) 1 then k - 1
    else bif Nat.beq (fdB k blks) 0 then k - 1
    else bif Nat.beq ((k / fdB k blks) % fdB k blks) 0 then
      fdB k blks * ih (k / fdB k blks)
    else (fdB k blks - 1) * ih (k / fdB k blks)) f

theorem phiA_succ (f k : ℕ) : phiA (f + 1) k =
    bif Nat.ble k 1 then 1
    else bif Nat.beq (Nat.gcd k P) 1 then k - 1
    else bif Nat.beq (fdB k blks) 0 then k - 1
    else bif Nat.beq ((k / fdB k blks) % fdB k blks) 0 then
      fdB k blks * phiA f (k / fdB k blks)
    else (fdB k blks - 1) * phiA f (k / fdB k blks) := rfl

theorem phiA_eq : ∀ f k : ℕ, 1 ≤ k → k < 2 ^ f → k < 271441 → phiA f k = φ k
  | 0, k, h1, hf, _ => by simp at hf; omega
  | f + 1, k, h1, hf, hk => by
    rw [phiA_succ]
    by_cases hk1 : k ≤ 1
    · have : k = 1 := by omega
      subst this
      rfl
    have hble : Nat.ble k 1 = false := by
      cases hb : Nat.ble k 1
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hk1
    by_cases hg : Nat.gcd k P = 1
    · have hp : k.Prime := prime_of_gcd (by omega) hk hg
      simp only [hble, Bool.cond_false, beq_true_of_eq hg, Bool.cond_true]
      exact (Nat.totient_prime hp).symm
    simp only [hble, Bool.cond_false, beq_false_of_ne hg]
    rcases fdS_spec k with ⟨h0, hn⟩ | ⟨hm, hdv⟩
    · have hp : k.Prime := prime_of_no_small (by omega) hk hn
      simp only [beq_true_of_eq h0, Bool.cond_true]
      exact (Nat.totient_prime hp).symm
    · generalize fdB k blks = p at hm hdv ⊢
      have hpp : p.Prime := smallPrimes_prime p hm
      have hp0 : p ≠ 0 := hpp.pos.ne'
      simp only [beq_false_of_ne hp0, Bool.cond_false]
      obtain ⟨r, rfl⟩ := hdv
      have hr : p * r / p = r := Nat.mul_div_cancel_left r hpp.pos
      rw [hr]
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; simp at h1
        · exact h
      have hrf : r < 2 ^ f := by
        have h2 : 2 * r ≤ p * r := Nat.mul_le_mul_right r hpp.two_le
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hrk : r < 271441 := by
        have h2 : 2 * r ≤ p * r := Nat.mul_le_mul_right r hpp.two_le
        omega
      have ih := phiA_eq f r hr1 hrf hrk
      by_cases hd : r % p = 0
      · simp only [beq_true_of_eq hd, Bool.cond_true, ih]
        exact (Nat.totient_mul_of_prime_of_dvd hpp (Nat.dvd_of_mod_eq_zero hd)).symm
      · simp only [beq_false_of_ne hd, Bool.cond_false, ih]
        exact (Nat.totient_mul_of_prime_of_not_dvd hpp
          (fun h => hd (Nat.mod_eq_zero_of_dvd h))).symm

/-! ### The sweep -/

/-- The check for one `k`. -/
noncomputable def stepOK (n S k : ℕ) : Bool := stepE S (phiA 19 k) (phiA 19 (n - k))

/-- The checks for `k` and `n - k` together, sharing the two totients. -/
noncomputable def stepP (n S k : ℕ) : Bool :=
  stepE S (phiA 19 k) (phiA 19 (n - k)) && stepE S (phiA 19 (n - k)) (phiA 19 k)

theorem stepP_ok {n S k : ℕ} (hk : k ≤ n) (h : stepP n S k = true) :
    stepOK n S k = true ∧ stepOK n S (n - k) = true := by
  unfold stepP at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  unfold stepOK
  rw [Nat.sub_sub_self hk]
  exact h.2

/-- The paired check for every `k` in `[a, a + c)`. -/
noncomputable def rangeP (n S a c : ℕ) : Bool :=
  (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a => bif stepP n S a then ih (a + 1) else false) c : ℕ → Bool) a

theorem rangeP_zero (n S a : ℕ) : rangeP n S a 0 = true := rfl

theorem rangeP_succ (n S a c : ℕ) :
    rangeP n S a (c + 1) = bif stepP n S a then rangeP n S (a + 1) c else false := rfl

theorem stepM_sound {S m : ℕ} (h : stepM S m = true) (h1 : (m - 1).Prime) (h2 : (m + 1).Prime) :
    S.testBit m = true := by
  unfold stepM at h
  by_cases h600 : 600 ≤ m
  · have hg1 : Nat.gcd (m - 1) P = 1 := gcd_of_prime (by omega) h1
    have hg2 : Nat.gcd (m + 1) P = 1 := gcd_of_prime (by omega) h2
    rw [Nat.ble_eq_true_of_le h600, beq_true_of_eq hg1, beq_true_of_eq hg2] at h
    simpa [bitAt_eq] using h
  · have hb : Nat.ble 600 m = false := by
      cases hb : Nat.ble 600 m
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h600
    rw [hb] at h
    simp at h

theorem stepOK_sound {n S k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hn : n ≤ 271441)
    (h : stepOK n S k = true) {m : ℕ} (hm : 4 * m = 4 * φ k + φ (n - k))
    (h1 : (m - 1).Prime) (h2 : (m + 1).Prime) : S.testBit m = true := by
  have ha : phiA 19 k = φ k := phiA_eq 19 k hk1 (by omega) (by omega)
  have he : phiA 19 (n - k) = φ (n - k) := phiA_eq 19 (n - k) (by omega) (by omega) (by omega)
  unfold stepOK stepE at h
  rw [ha, he] at h
  have hmod : φ (n - k) % 4 = 0 := by omega
  have hm' : φ k + φ (n - k) / 4 = m := by omega
  rw [beq_true_of_eq hmod, hm'] at h
  exact stepM_sound (by simpa using h) h1 h2

theorem rangeP_sound (n S : ℕ) : ∀ c a : ℕ, rangeP n S a c = true →
    ∀ k, a ≤ k → k < a + c → stepP n S k = true
  | 0, a, _, k, h1, h2 => by omega
  | c + 1, a, h, k, h1, h2 => by
    rw [rangeP_succ] at h
    cases hs : stepP n S a
    · rw [hs] at h; simp at h
    · rw [hs] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hs
      · exact rangeP_sound n S c (a + 1) (by simpa using h) k hlt (by omega)

/-- If the sweep succeeds, every `k` that works for `n` has its `m` in the list. -/
theorem works_mem {n : ℕ} {L : List ℕ} (hn : n ≤ 271441)
    (h : ∀ k, 1 ≤ k → k < n → stepOK n (bitsOf L) k = true) {k : ℕ} (hw : Works n k) :
    ∃ m ∈ L, (q m + 1).Prime := by
  obtain ⟨hk0, hkn, m, hm, h1, h2, h3⟩ := hw
  exact ⟨m, mem_of_testBit_bitsOf (stepOK_sound hk0 hkn hn (h k hk0 hkn) hm h1 h2), h3⟩

theorem rangeP_append (n S : ℕ) : ∀ c a d : ℕ, rangeP n S a c = true →
    rangeP n S (a + c) d = true → rangeP n S a (c + d) = true
  | 0, a, d, _, h2 => by simpa using h2
  | c + 1, a, d, h1, h2 => by
    rw [rangeP_succ] at h1
    cases hs : stepP n S a
    · rw [hs] at h1; simp at h1
    · rw [hs] at h1
      have h1' : rangeP n S (a + 1) c = true := by simpa using h1
      have h2' : rangeP n S (a + 1 + c) d = true := by
        have : a + 1 + c = a + (c + 1) := by omega
        rw [this]; exact h2
      have ih := rangeP_append n S c (a + 1) d h1' h2'
      have hcd : c + 1 + d = (c + d) + 1 := by omega
      rw [hcd, rangeP_succ, hs]
      simpa using ih

theorem rangeP_glue {n S a c b d s : ℕ} (hb : b = a + c) (hs : s = c + d)
    (h1 : rangeP n S a c = true) (h2 : rangeP n S b d = true) : rangeP n S a s = true := by
  subst hb hs
  exact rangeP_append n S c a d h1 h2

/-- The bitmask of `mList`. -/
def Sbits : ℕ := bitsOf mList

end Sun46

/-! ## Module Sweeps -/

/-! Each theorem checks a run of values of `k`, each with `267497 - k`, inside the kernel;
then the runs are joined. -/

namespace Sun46

theorem chunk_0 : rangeP 267497 Sbits 1 4000 = true := by decide +kernel
theorem chunk_1 : rangeP 267497 Sbits 4001 4000 = true := by decide +kernel
theorem chunk_2 : rangeP 267497 Sbits 8001 4000 = true := by decide +kernel
theorem chunk_3 : rangeP 267497 Sbits 12001 4000 = true := by decide +kernel
theorem chunk_4 : rangeP 267497 Sbits 16001 4000 = true := by decide +kernel
theorem chunk_5 : rangeP 267497 Sbits 20001 4000 = true := by decide +kernel
theorem chunk_6 : rangeP 267497 Sbits 24001 4000 = true := by decide +kernel
theorem chunk_7 : rangeP 267497 Sbits 28001 4000 = true := by decide +kernel
theorem chunk_8 : rangeP 267497 Sbits 32001 4000 = true := by decide +kernel
theorem chunk_9 : rangeP 267497 Sbits 36001 4000 = true := by decide +kernel
theorem chunk_10 : rangeP 267497 Sbits 40001 4000 = true := by decide +kernel
theorem chunk_11 : rangeP 267497 Sbits 44001 4000 = true := by decide +kernel
theorem chunk_12 : rangeP 267497 Sbits 48001 4000 = true := by decide +kernel
theorem chunk_13 : rangeP 267497 Sbits 52001 4000 = true := by decide +kernel
theorem chunk_14 : rangeP 267497 Sbits 56001 4000 = true := by decide +kernel
theorem chunk_15 : rangeP 267497 Sbits 60001 4000 = true := by decide +kernel
theorem chunk_16 : rangeP 267497 Sbits 64001 4000 = true := by decide +kernel
theorem chunk_17 : rangeP 267497 Sbits 68001 4000 = true := by decide +kernel
theorem chunk_18 : rangeP 267497 Sbits 72001 4000 = true := by decide +kernel
theorem chunk_19 : rangeP 267497 Sbits 76001 4000 = true := by decide +kernel
theorem chunk_20 : rangeP 267497 Sbits 80001 4000 = true := by decide +kernel
theorem chunk_21 : rangeP 267497 Sbits 84001 4000 = true := by decide +kernel
theorem chunk_22 : rangeP 267497 Sbits 88001 4000 = true := by decide +kernel
theorem chunk_23 : rangeP 267497 Sbits 92001 4000 = true := by decide +kernel
theorem chunk_24 : rangeP 267497 Sbits 96001 4000 = true := by decide +kernel
theorem chunk_25 : rangeP 267497 Sbits 100001 4000 = true := by decide +kernel
theorem chunk_26 : rangeP 267497 Sbits 104001 4000 = true := by decide +kernel
theorem chunk_27 : rangeP 267497 Sbits 108001 4000 = true := by decide +kernel
theorem chunk_28 : rangeP 267497 Sbits 112001 4000 = true := by decide +kernel
theorem chunk_29 : rangeP 267497 Sbits 116001 4000 = true := by decide +kernel
theorem chunk_30 : rangeP 267497 Sbits 120001 4000 = true := by decide +kernel
theorem chunk_31 : rangeP 267497 Sbits 124001 4000 = true := by decide +kernel
theorem chunk_32 : rangeP 267497 Sbits 128001 4000 = true := by decide +kernel
theorem chunk_33 : rangeP 267497 Sbits 132001 1748 = true := by decide +kernel

theorem glue_0 : rangeP 267497 Sbits 1 4000 = true := chunk_0
theorem glue_1 : rangeP 267497 Sbits 1 8000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_0 chunk_1
theorem glue_2 : rangeP 267497 Sbits 1 12000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_1 chunk_2
theorem glue_3 : rangeP 267497 Sbits 1 16000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_2 chunk_3
theorem glue_4 : rangeP 267497 Sbits 1 20000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_3 chunk_4
theorem glue_5 : rangeP 267497 Sbits 1 24000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_4 chunk_5
theorem glue_6 : rangeP 267497 Sbits 1 28000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_5 chunk_6
theorem glue_7 : rangeP 267497 Sbits 1 32000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_6 chunk_7
theorem glue_8 : rangeP 267497 Sbits 1 36000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_7 chunk_8
theorem glue_9 : rangeP 267497 Sbits 1 40000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_8 chunk_9
theorem glue_10 : rangeP 267497 Sbits 1 44000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_9 chunk_10
theorem glue_11 : rangeP 267497 Sbits 1 48000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_10 chunk_11
theorem glue_12 : rangeP 267497 Sbits 1 52000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_11 chunk_12
theorem glue_13 : rangeP 267497 Sbits 1 56000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_12 chunk_13
theorem glue_14 : rangeP 267497 Sbits 1 60000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_13 chunk_14
theorem glue_15 : rangeP 267497 Sbits 1 64000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_14 chunk_15
theorem glue_16 : rangeP 267497 Sbits 1 68000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_15 chunk_16
theorem glue_17 : rangeP 267497 Sbits 1 72000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_16 chunk_17
theorem glue_18 : rangeP 267497 Sbits 1 76000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_17 chunk_18
theorem glue_19 : rangeP 267497 Sbits 1 80000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_18 chunk_19
theorem glue_20 : rangeP 267497 Sbits 1 84000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_19 chunk_20
theorem glue_21 : rangeP 267497 Sbits 1 88000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_20 chunk_21
theorem glue_22 : rangeP 267497 Sbits 1 92000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_21 chunk_22
theorem glue_23 : rangeP 267497 Sbits 1 96000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_22 chunk_23
theorem glue_24 : rangeP 267497 Sbits 1 100000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_23 chunk_24
theorem glue_25 : rangeP 267497 Sbits 1 104000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_24 chunk_25
theorem glue_26 : rangeP 267497 Sbits 1 108000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_25 chunk_26
theorem glue_27 : rangeP 267497 Sbits 1 112000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_26 chunk_27
theorem glue_28 : rangeP 267497 Sbits 1 116000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_27 chunk_28
theorem glue_29 : rangeP 267497 Sbits 1 120000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_28 chunk_29
theorem glue_30 : rangeP 267497 Sbits 1 124000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_29 chunk_30
theorem glue_31 : rangeP 267497 Sbits 1 128000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_30 chunk_31
theorem glue_32 : rangeP 267497 Sbits 1 132000 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_31 chunk_32
theorem glue_33 : rangeP 267497 Sbits 1 133748 = true :=
  rangeP_glue (by norm_num) (by norm_num) glue_32 chunk_33

theorem sweep_all : rangeP 267497 Sbits 1 133748 = true := glue_33

end Sun46

/-! ## Module Final -/

/-!
# Sun's Conjecture 4.6 is false

`Sun46.Conjecture` (see `Sun46/Statement.lean`) fails at `n = 267497`.

* `sweep_all` (`Sun46/Sweeps.lean`): for every `k` from `1` to `267496`, if
  `m = φ(k) + φ(267497 - k)/4` is an integer with `m - 1` and `m + 1` prime, then `m` is one of the
  `1752` numbers in `mList`.
* `q_comp` (`Sun46/Values.lean`): for each of them the certificate shows `q m + 1` composite.
-/

namespace Sun46

/-- `q m + 1` is not prime for any `m` in the certificate list. -/
theorem not_prime_of_mem : ∀ c ∈ certL, ¬ (q c.1 + 1).Prime := by
  intro c hc
  have hle : c.1 ≤ Nq := Nat.le_of_ble_eq_true (List.all_eq_true.mp certL_le c hc)
  exact compOK_sound (q_lt c.1 hle) (q_comp c hc)

/-- No `k` works for `n = 267497`. -/
theorem no_works : ¬ ∃ k, Works 267497 k := by
  rintro ⟨k, hw⟩
  have hstep : ∀ k, 1 ≤ k → k < 267497 → stepOK 267497 (bitsOf mList) k = true := by
    intro k h1 h2
    by_cases hk : k ≤ 133748
    · exact (stepP_ok (by omega) (rangeP_sound 267497 Sbits 133748 1 sweep_all k h1
        (by omega))).1
    · have h := (stepP_ok (k := 267497 - k) (by omega) (rangeP_sound 267497 Sbits 133748 1
        sweep_all (267497 - k) (by omega) (by omega))).2
      rwa [Nat.sub_sub_self (by omega)] at h
  obtain ⟨m, hm, hp⟩ := works_mem (by norm_num) hstep hw
  simp only [mList, List.mem_map] at hm
  obtain ⟨c, hc, rfl⟩ := hm
  exact not_prime_of_mem c hc hp

/-- **Sun's Conjecture 4.6 is false.** -/
theorem conjecture_false : ¬ Conjecture := fun h => no_works (h 267497 (by norm_num))

end Sun46

/-- The statement of `OMA.S_oeis_a235343.main` fails at `n = 267497`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a235343.main) := by
  intro h
  obtain ⟨k, f, hk0, hkn, hf, h1, h2, h3⟩ := h 267497 (by norm_num)
  exact Sun46.no_works ⟨k, hk0, hkn, f, hf, h1, h2, h3⟩
