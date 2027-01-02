import FormalConjectures.OEIS.«215926»

/-!
Bertrand's Postulate Bound, Unconditional Upper Bound `a (nextPrimeTwoPow m) ≤ 2 ^ m`, and
Prime-Gap Minimality Decomposition for OEIS A215926 Conjecture 2

Proves unconditionally for every `m ≥ 1`:
1. Prime specification (`nextPrimeTwoPow_spec`): `p := nextPrimeTwoPow m` is prime,
   satisfies `2 ^ m < p`, and is the least such prime (so every integer in `(2 ^ m, p)` is
   composite).
2. Bertrand upper bound (`nextPrimeTwoPow_lt_two_pow_succ`): by Bertrand's postulate,
   `nextPrimeTwoPow m < 2 ^ (m + 1)`.
3. Deficiency of powers of two (`two_pow_deficient`): `2 ^ m` is always deficient since
   `∑ d ∈ (2 ^ m).divisors, d = 2 ^ (m + 1) - 1 < 2 * 2 ^ m`.
4. Unconditional non-deficiency (`two_pow_mul_nextPrimeTwoPow_nondeficient`): because `p` is
   an odd prime with `p < 2 ^ (m + 1)`, `σ(2 ^ m * p) = (2 ^ (m + 1) - 1) * (p + 1) ≥ 2 * (2 ^ m * p)`,
   so `2 ^ m * nextPrimeTwoPow m` is perfect or abundant.
5. Unconditional upper bound (`a_nextPrimeTwoPow_le`): `a (nextPrimeTwoPow m) ≤ 2 ^ m`.

Reduces `OeisA215926.conjecture_2` into three clean, independent subproblems:
* `H1`: Lower sharpness at `p = nextPrimeTwoPow m`: no deficient multiplier `k < 2 ^ m`
  makes `k * p` perfect or abundant.
* `H2`: Initial-segment exclusion: no `n` with `2 ≤ n ≤ 2 ^ m` satisfies `a n = 2 ^ m`.
* `H3`: Composite prime-gap exclusion: no composite `n` in `(2 ^ m, nextPrimeTwoPow m)`
  satisfies `a n = 2 ^ m`.
-/

namespace OMA.R_OeisA215926_conjecture_2_R3

open OeisA215926 ArithmeticFunction

private lemma nextPrimeTwoPow_nonempty (m : ℕ) :
    {p : ℕ | 2 ^ m < p ∧ p.Prime}.Nonempty := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ m + 1)
  exact ⟨p, by omega, hp_prime⟩

private lemma nextPrimeTwoPow_spec (m : ℕ) :
    2 ^ m < nextPrimeTwoPow m ∧ (nextPrimeTwoPow m).Prime ∧
    ∀ p : ℕ, 2 ^ m < p → p.Prime → nextPrimeTwoPow m ≤ p := by
  have hmem := Nat.sInf_mem (nextPrimeTwoPow_nonempty m)
  refine ⟨hmem.1, hmem.2, fun p hp1 hp2 => ?_⟩
  exact Nat.sInf_le ⟨hp1, hp2⟩

private lemma nextPrimeTwoPow_lt_two_pow_succ {m : ℕ} (hm : 1 ≤ m) :
    nextPrimeTwoPow m < 2 ^ (m + 1) := by
  have hne : 2 ^ m ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) hne
  have hpow_eq : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
  rw [hpow_eq] at hp_le
  have hle_p : nextPrimeTwoPow m ≤ p := (nextPrimeTwoPow_spec m).2.2 p hp_gt hp_prime
  have hnot_eq : p ≠ 2 ^ (m + 1) := by
    intro heq
    have h2dvd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
    rw [← heq] at h2dvd
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2dvd).symm
    have h2le : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  omega

private lemma geom_sum_two (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), 2 ^ i) + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

private lemma sum_divisors_two_pow (m : ℕ) :
    ∑ d ∈ (2 ^ m).divisors, d = 2 ^ (m + 1) - 1 := by
  have hsig : sigma 1 (2 ^ m) = ∑ d ∈ (2 ^ m).divisors, d := by
    simp [sigma_apply]
  rw [← hsig, sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom := geom_sum_two m
  omega

private lemma two_pow_deficient (m : ℕ) : (2 ^ m).Deficient := by
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hsum : ∑ d ∈ (2 ^ m).properDivisors, d + 2 ^ m = ∑ d ∈ (2 ^ m).divisors, d :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
  rw [sum_divisors_two_pow] at hsum
  have hpos2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  unfold Nat.Deficient
  omega

private lemma sum_divisors_prime_mul_two_pow {m p : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hgt : 2 ^ m < p) :
    ∑ d ∈ (2 ^ m * p).divisors, d = (2 ^ (m + 1) - 1) * (p + 1) := by
  have h2le : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hne2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne2)
  have hcop : Nat.Coprime (2 ^ m) p := hcop2.pow_left m
  have hsig : sigma 1 (2 ^ m * p) = ∑ d ∈ (2 ^ m * p).divisors, d := by
    simp [sigma_apply]
  rw [← hsig, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hs1 : sigma 1 (2 ^ m) = 2 ^ (m + 1) - 1 := by
    rw [← sum_divisors_two_pow]
    simp [sigma_apply]
  have hs2 : sigma 1 p = p + 1 := by
    have h := sigma_one_apply_prime_pow hp (i := 1)
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero] at h
    omega
  rw [hs1, hs2]

private lemma two_pow_mul_nextPrimeTwoPow_nondeficient {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ m * nextPrimeTwoPow m).Perfect ∨ (2 ^ m * nextPrimeTwoPow m).Abundant := by
  set p := nextPrimeTwoPow m
  have hspec := nextPrimeTwoPow_spec m
  have hlt : p < 2 ^ (m + 1) := nextPrimeTwoPow_lt_two_pow_succ hm
  have hpos : 0 < 2 ^ m * p := Nat.mul_pos (Nat.pow_pos (by decide)) hspec.2.1.pos
  have hsum : ∑ d ∈ (2 ^ m * p).divisors, d = (2 ^ (m + 1) - 1) * (p + 1) :=
    sum_divisors_prime_mul_two_pow hm hspec.2.1 hspec.1
  have hineq : 2 * (2 ^ m * p) ≤ ∑ d ∈ (2 ^ m * p).divisors, d := by
    rw [hsum]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
    have h2 : 2 * (2 ^ m * p) = 2 ^ (m + 1) * p := by ring
    rw [h2]
    have h3 : (2 ^ (m + 1) - 1) * (p + 1) + (p + 1) = 2 ^ (m + 1) * (p + 1) := by
      zify [h1]
      ring
    have h4 : 2 ^ (m + 1) * (p + 1) = 2 ^ (m + 1) * p + 2 ^ (m + 1) := by ring
    omega
  rcases eq_or_lt_of_le hineq with heq | hgt
  · left
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mpr heq.symm
  · right
    exact (Nat.abundant_iff_sum_divisors).mpr hgt

private lemma a_nextPrimeTwoPow_le {m : ℕ} (hm : 1 ≤ m) :
    a (nextPrimeTwoPow m) ≤ 2 ^ m := by
  exact Nat.sInf_le ⟨two_pow_deficient m, two_pow_mul_nextPrimeTwoPow_nondeficient hm⟩

/-- Lower sharpness at `p = nextPrimeTwoPow m`: no deficient multiplier `k < 2 ^ m` makes
`k * p` perfect or abundant. -/
def H1 : Prop :=
  ∀ m k : ℕ, 1 ≤ m → k < 2 ^ m → k.Deficient →
    ¬ ((k * nextPrimeTwoPow m).Perfect ∨ (k * nextPrimeTwoPow m).Abundant)

/-- Initial-segment exclusion: no `n` in `[2, 2 ^ m]` satisfies `a n = 2 ^ m`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 2 ≤ n → n ≤ 2 ^ m → a n ≠ 2 ^ m

/-- Composite prime-gap exclusion: no composite `n` in `(2 ^ m, nextPrimeTwoPow m)` satisfies
`a n = 2 ^ m`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 2 ^ m < n → n < nextPrimeTwoPow m → ¬ n.Prime → a n ≠ 2 ^ m

theorem main : H1 → H2 → H3 → type_of% @OeisA215926.conjecture_2 := by
  intro h1 h2 h3 m hm
  have hspec := nextPrimeTwoPow_spec m
  have h2le : 2 ≤ nextPrimeTwoPow m := hspec.2.1.two_le
  have ha_eq : a (nextPrimeTwoPow m) = 2 ^ m := by
    have hle : a (nextPrimeTwoPow m) ≤ 2 ^ m := a_nextPrimeTwoPow_le hm
    have hne_set :
        {k : ℕ | k.Deficient ∧ ((k * nextPrimeTwoPow m).Perfect ∨
          (k * nextPrimeTwoPow m).Abundant)}.Nonempty :=
      ⟨2 ^ m, two_pow_deficient m, two_pow_mul_nextPrimeTwoPow_nondeficient hm⟩
    have hmem := Nat.sInf_mem hne_set
    have hge : 2 ^ m ≤ a (nextPrimeTwoPow m) := by
      by_contra hlt
      push Not at hlt
      exact h1 m (a (nextPrimeTwoPow m)) hm hlt hmem.1 hmem.2
    exact le_antisymm hle hge
  refine ⟨⟨h2le, ha_eq⟩, ?_⟩
  intro n ⟨hn2, han⟩
  by_contra hlt
  push Not at hlt
  rcases le_or_gt n (2 ^ m) with hle_pow | hgt_pow
  · exact h2 m n hm hn2 hle_pow han
  · have hnotp : ¬ n.Prime := by
      intro hp
      have := hspec.2.2 n hgt_pow hp
      omega
    exact h3 m n hm hgt_pow hlt hnotp han

end OMA.R_OeisA215926_conjecture_2_R3
