import OMAReductions.R_oeis_a270026_R1_H1_R1
import Mathlib

/-!
# Ternary tails of 2^(6k+5) - 1

Source: https://oeis.org/A270026

The power 2^6 has order 3^58 modulo 3^60, because 2 has order φ(3^60) = 2 * 3^59. So the lowest
60 ternary digits of 2^(6k+5) - 1 depend only on k mod 3^58. For k ≥ 15 the number is at least
3^59, so a zero among these digits is a digit of the number. The cases k < 15 are checked
directly: each has a zero at one of the positions 2 to 6. So only k ≥ 15 in the residue classes
whose 60-digit tail is zero-free remain open, about (2/3)^60 < 3 * 10^-11 of all classes. They are
split by the parity of k.
-/

namespace OMA.R_oeis_a270026_R1_H1_R1_H2_R1

/-- Even k whose 60-digit ternary tail, read through the period, has no zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 15 ≤ k → k % 2 = 0 →
    (∀ i < 60, (2 ^ (6 * (k % 3 ^ 58) + 5) - 1) % 3 ^ 60 / 3 ^ i % 3 ≠ 0) →
    0 ∈ Nat.digits 3 (2 ^ (6 * k + 5) - 1)

/-- Odd k whose 60-digit ternary tail, read through the period, has no zero. -/
def H2 : Prop :=
  ∀ k : ℕ, 15 ≤ k → k % 2 = 1 →
    (∀ i < 60, (2 ^ (6 * (k % 3 ^ 58) + 5) - 1) % 3 ^ 60 / 3 ^ i % 3 ≠ 0) →
    0 ∈ Nat.digits 3 (2 ^ (6 * k + 5) - 1)

/-- A digit value at a position below the length is a digit. -/
lemma digit {n i d : ℕ} (lo : 3 ^ i ≤ n) (hd : n / 3 ^ i % 3 = d) : d ∈ Nat.digits 3 n := by
  have h : i < (Nat.digits 3 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 3) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 3)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, hd] at e
  change (Nat.digits 3 n)[i] = d at e
  rw [← e]
  exact List.getElem_mem h

/-- A digit below position 60 only depends on the residue modulo 3^60. -/
lemma low {n i : ℕ} (hi : i < 60) : n % 3 ^ 60 / 3 ^ i % 3 = n / 3 ^ i % 3 := by
  have split : 3 ^ 60 = 3 ^ i * 3 ^ (60 - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 3 (by omega)

lemma period (k : ℕ) :
    (2 ^ (6 * k + 5) - 1) % 3 ^ 60 = (2 ^ (6 * (k % 3 ^ 58) + 5) - 1) % 3 ^ 60 := by
  have tot : Nat.totient (3 ^ 60) = 2 * 3 ^ 59 := by
    rw [Nat.totient_prime_pow Nat.prime_three (by norm_num)]
    norm_num
  have unit : 2 ^ (2 * 3 ^ 59) ≡ 1 [MOD 3 ^ 60] := by
    rw [← tot]
    exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right 60 (by norm_num))
  have key := (unit.pow (k / 3 ^ 58)).mul_left (2 ^ (6 * (k % 3 ^ 58) + 5))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add] at key
  have e : 6 * (k % 3 ^ 58) + 5 + 2 * 3 ^ 59 * (k / 3 ^ 58) = 6 * k + 5 := by
    have := Nat.mod_add_div k (3 ^ 58)
    have h3 : 2 * 3 ^ 59 = 6 * 3 ^ 58 := by norm_num
    rw [h3]
    linarith
  rw [e] at key
  refine Nat.ModEq.add_right_cancel' 1 ?_
  rwa [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel Nat.one_le_two_pow]

lemma big {k i : ℕ} (hk : 15 ≤ k) (hi : i < 60) : 3 ^ i ≤ 2 ^ (6 * k + 5) - 1 :=
  calc 3 ^ i ≤ 3 ^ 59 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 2 ^ 95 - 1 := by norm_num
    _ ≤ 2 ^ (6 * k + 5) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1

theorem main : H1 → H2 → OMA.R_oeis_a270026_R1_H1_R1.H2 := by
  intro h1 h2 k
  by_cases small : k < 15
  · interval_cases k
    · exact digit (i := 2) (by norm_num) (by norm_num)
    · exact digit (i := 3) (by norm_num) (by norm_num)
    · exact digit (i := 3) (by norm_num) (by norm_num)
    · exact digit (i := 2) (by norm_num) (by norm_num)
    · exact digit (i := 4) (by norm_num) (by norm_num)
    · exact digit (i := 4) (by norm_num) (by norm_num)
    · exact digit (i := 2) (by norm_num) (by norm_num)
    · exact digit (i := 4) (by norm_num) (by norm_num)
    · exact digit (i := 4) (by norm_num) (by norm_num)
    · exact digit (i := 2) (by norm_num) (by norm_num)
    · exact digit (i := 3) (by norm_num) (by norm_num)
    · exact digit (i := 3) (by norm_num) (by norm_num)
    · exact digit (i := 2) (by norm_num) (by norm_num)
    · exact digit (i := 5) (by norm_num) (by norm_num)
    · exact digit (i := 6) (by norm_num) (by norm_num)

  · by_cases hyp : ∀ i < 60, (2 ^ (6 * (k % 3 ^ 58) + 5) - 1) % 3 ^ 60 / 3 ^ i % 3 ≠ 0
    · rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact h1 k (by omega) h hyp
      · exact h2 k (by omega) h hyp
    · push Not at hyp
      obtain ⟨i, hi, z⟩ := hyp
      rw [← period k, low hi] at z
      exact digit (big (by omega) hi) z

end OMA.R_oeis_a270026_R1_H1_R1_H2_R1
