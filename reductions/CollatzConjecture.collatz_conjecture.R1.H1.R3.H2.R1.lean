import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R3
import Mathlib

/-!
# Terras (1976) Mod 1024 2-Adic Stopping-Time Elimination Reduction

Reduces `CollatzConjecture.collatz_conjecture.R1.H1.R3.H2` by proving Terras 2-adic parity
periodicity (`T^[i] n % 2 = T^[i] (n % 2^m) % 2` for `i < m`) inline and restricting the
strictly expanding shell hypothesis `H1` to the 64 surviving residues mod 1024 (eliminating
960 / 1024 = 93.75% of all natural numbers via finite sieve `H2`).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1

open Finset

private lemma shortcut_mod_two_pow (k a b : ℕ)
    (h : a % 2 ^ (k + 1) = b % 2 ^ (k + 1)) :
    (if a % 2 = 0 then a / 2 else (3 * a + 1) / 2) % 2 ^ k =
      (if b % 2 = 0 then b / 2 else (3 * b + 1) / 2) % 2 ^ k := by
  have hdvd : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ]; exact dvd_mul_left 2 _
  have hpar : a % 2 = b % 2 := by
    rw [← Nat.mod_mod_of_dvd a hdvd, ← Nat.mod_mod_of_dvd b hdvd, h]
  have ha_eq : a = 2 ^ (k + 1) * (a / 2 ^ (k + 1)) + a % 2 ^ (k + 1) := (Nat.div_add_mod a _).symm
  have hb_eq : b = 2 ^ (k + 1) * (b / 2 ^ (k + 1)) + b % 2 ^ (k + 1) := (Nat.div_add_mod b _).symm
  by_cases ha0 : a % 2 = 0
  · have hb0 : b % 2 = 0 := hpar.symm.trans ha0
    rw [if_pos ha0, if_pos hb0]
    have ha_div : a / 2 = 2 ^ k * (a / 2 ^ (k + 1)) + a % 2 ^ (k + 1) / 2 := by
      conv_lhs => rw [ha_eq]
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, Nat.mul_add_div (by norm_num : 0 < 2)]
    have hb_div : b / 2 = 2 ^ k * (b / 2 ^ (k + 1)) + b % 2 ^ (k + 1) / 2 := by
      conv_lhs => rw [hb_eq]
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, Nat.mul_add_div (by norm_num : 0 < 2)]
    rw [ha_div, hb_div, Nat.mul_add_mod, Nat.mul_add_mod, h]
  · have hb0 : b % 2 ≠ 0 := by omega
    rw [if_neg ha0, if_neg hb0]
    have ha_div : (3 * a + 1) / 2 =
        2 ^ k * (3 * (a / 2 ^ (k + 1))) + (3 * (a % 2 ^ (k + 1)) + 1) / 2 := by
      have h3a : 3 * a + 1 =
          2 * (2 ^ k * (3 * (a / 2 ^ (k + 1)))) + (3 * (a % 2 ^ (k + 1)) + 1) := by
        conv_lhs => rw [ha_eq]
        rw [pow_succ]; ring
      rw [h3a, Nat.mul_add_div (by norm_num : 0 < 2)]
    have hb_div : (3 * b + 1) / 2 =
        2 ^ k * (3 * (b / 2 ^ (k + 1))) + (3 * (b % 2 ^ (k + 1)) + 1) / 2 := by
      have h3b : 3 * b + 1 =
          2 * (2 ^ k * (3 * (b / 2 ^ (k + 1)))) + (3 * (b % 2 ^ (k + 1)) + 1) := by
        conv_lhs => rw [hb_eq]
        rw [pow_succ]; ring
      rw [h3b, Nat.mul_add_div (by norm_num : 0 < 2)]
    rw [ha_div, hb_div, Nat.mul_add_mod, Nat.mul_add_mod, h]

private lemma shortcut_iter_mod_two_pow (i : ℕ) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    ∀ k a b : ℕ, a % 2 ^ (k + i) = b % 2 ^ (k + i) → T^[i] a % 2 ^ k = T^[i] b % 2 ^ k := by
  intro T
  induction i with
  | zero =>
    intro k a b h
    simpa using h
  | succ i ih =>
    intro k a b h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply shortcut_mod_two_pow k
    apply ih (k + 1) a b
    have heq : k + 1 + i = k + (i + 1) := by omega
    rw [heq]
    exact h

private lemma shortcut_iter_parity_mod (m i n : ℕ) (hi : i < m) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    T^[i] n % 2 = T^[i] (n % 2 ^ m) % 2 := by
  intro T
  have h1 := shortcut_iter_mod_two_pow i 1 n (n % 2 ^ m) (by
    have hdvd : 2 ^ (1 + i) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    exact (Nat.mod_mod_of_dvd n hdvd).symm)
  simpa using h1

private lemma shortcut_ones_mod_1024 (n d : ℕ) (hd : d ≤ 10) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    ((Finset.range d).filter fun i => T^[i] n % 2 = 1).card =
      ((Finset.range d).filter fun i => T^[i] (n % 1024) % 2 = 1).card := by
  intro T
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hilt : i < 10 := lt_of_lt_of_le (Finset.mem_range.mp hi) hd
  have hpar := shortcut_iter_parity_mod 10 i n hilt
  change T^[i] n % 2 = T^[i] (n % 2 ^ 10) % 2 at hpar
  have h1024 : 2 ^ 10 = 1024 := by norm_num
  rw [h1024] at hpar
  rw [hpar]

/-- On arbitrarily high dyadic shells, every strictly expanding shortcut Collatz trajectory whose
starting value lies in the 64 surviving Terras residue classes mod 1024 accumulates a reciprocal
multiplier sum exceeding `31^m` in finite time. -/
def H1 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let S10 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]
  ∀ M : ℕ, ∃ m ≥ M, ∀ n : ℕ, 32 ^ m ≤ n → n < 2 * 32 ^ m → n % 1024 ∈ S10 →
    (∀ d : ℕ, 0 < d → 2 ^ d < 3 ^ ((Finset.range d).filter fun i => T^[i] n % 2 = 1).card) →
    ∃ k : ℕ, (31 : ℚ) ^ m < ∑ i ∈ Finset.range k,
      (2 : ℚ) ^ i / 3 ^ ((Finset.range i).filter fun j => T^[j] n % 2 = 1).card

/-- Terras (1976) finite 2-adic stopping-time sieve mod 1024: every residue `r < 1024` whose
first 10 shortcut Collatz prefixes are strictly expanding (`2^d < 3^ones(d, r)` for `1 ≤ d ≤ 10`)
belongs to the 64-element set `S10` (eliminating 960 / 1024 = 93.75% of all natural numbers). -/
def H2 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let S10 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]
  ∀ r < 1024,
    (∀ d : ℕ, 0 < d → d ≤ 10 →
      2 ^ d < 3 ^ ((Finset.range d).filter fun i => T^[i] r % 2 = 1).card) →
    r ∈ S10

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3.H2 := by
  intro hShell hSieve M
  obtain ⟨m, hm, hRun⟩ := hShell M
  refine ⟨m, hm, fun n hlo hhi hexp => ?_⟩
  have hmem : n % 1024 ∈ [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] := by
    apply hSieve (n % 1024) (Nat.mod_lt n (by norm_num))
    intro d hd hd10
    have hcard := shortcut_ones_mod_1024 n d hd10
    rw [← hcard]
    exact hexp d hd
  exact hRun n hlo hhi hmem hexp

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1
