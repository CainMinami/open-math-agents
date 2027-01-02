import OMAReductions.R_oeis_a236673_R1_H2_R1_H2_R1
import Mathlib

/-!
# Tails of the powers of three that miss a digit

Source: https://oeis.org/A236673

The last 100 decimal digits of 3^n repeat with period 4 * 10^99 = φ(10^100), by Euler's theorem.
Every digit that occurs among them is a digit of 3^n, because n > 10015 gives 3^n ≥ 10^99. So
only exponents whose 100-digit tail misses some decimal digit remain open. These form a set of
residue classes modulo 4 * 10^99, at most 10 * 0.9^100 < 3 * 10^-4 of all classes. They are
split by the parity of n, which the residue determines.
-/

namespace OMA.R_oeis_a236673_R1_H2_R1_H2_R1_H2_R1

/-- Even exponents whose last 100 digits, read through the period, miss some digit. -/
def H1 : Prop :=
  ∀ n : ℕ, 10015 < n → n % 2 = 0 →
    (∃ d < 10, ∀ i < 100, 3 ^ (n % (4 * 10 ^ 99)) % 10 ^ 100 / 10 ^ i % 10 ≠ d) →
    OMA.S_oeis_a236673.IsPandigitalPow3 n

/-- Odd exponents whose last 100 digits, read through the period, miss some digit. -/
def H2 : Prop :=
  ∀ n : ℕ, 10015 < n → n % 2 = 1 →
    (∃ d < 10, ∀ i < 100, 3 ^ (n % (4 * 10 ^ 99)) % 10 ^ 100 / 10 ^ i % 10 ≠ d) →
    OMA.S_oeis_a236673.IsPandigitalPow3 n

/-- A digit at a position below the length. -/
lemma digit {n i d : ℕ} (lo : 10 ^ i ≤ n) (hd : n / 10 ^ i % 10 = d) :
    d ∈ Nat.digits 10 n := by
  have h : i < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, hd] at e
  change (Nat.digits 10 n)[i] = d at e
  rw [← e]
  exact List.getElem_mem h

/-- A digit below position 100 only depends on the residue modulo 10^100. -/
lemma low {n i : ℕ} (hi : i < 100) : n % 10 ^ 100 / 10 ^ i % 10 = n / 10 ^ i % 10 := by
  have split : 10 ^ 100 = 10 ^ i * 10 ^ (100 - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 10 (by omega)

lemma big {n i : ℕ} (hn : 10015 < n) (hi : i < 100) : 10 ^ i ≤ 3 ^ n :=
  calc 10 ^ i ≤ (3 ^ 3) ^ i := Nat.pow_le_pow_left (by norm_num) i
    _ = 3 ^ (3 * i) := by rw [← pow_mul]
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma period (n : ℕ) : 3 ^ n % 10 ^ 100 = 3 ^ (n % (4 * 10 ^ 99)) % 10 ^ 100 := by
  have tot : Nat.totient (10 ^ 100) = 4 * 10 ^ 99 := by
    rw [show (10 : ℕ) ^ 100 = 2 ^ 100 * 5 ^ 100 by norm_num,
      Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two (by norm_num),
      Nat.totient_prime_pow Nat.prime_five (by norm_num)]
    norm_num
  have unit : 3 ^ (4 * 10 ^ 99) ≡ 1 [MOD 10 ^ 100] := by
    rw [← tot]
    exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right 100 (by norm_num))
  have key := (unit.pow (n / (4 * 10 ^ 99))).mul_left (3 ^ (n % (4 * 10 ^ 99)))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at key
  exact key

theorem main : H1 → H2 → OMA.R_oeis_a236673_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases miss : ∃ d < 10, ∀ i < 100, 3 ^ (n % (4 * 10 ^ 99)) % 10 ^ 100 / 10 ^ i % 10 ≠ d
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h1 n hn h miss
    · exact h2 n hn h miss
  · push Not at miss
    intro d hd
    obtain ⟨i, hi, eq⟩ := miss d hd
    rw [← period n, low hi] at eq
    exact digit (big hn hi) eq

end OMA.R_oeis_a236673_R1_H2_R1_H2_R1_H2_R1
