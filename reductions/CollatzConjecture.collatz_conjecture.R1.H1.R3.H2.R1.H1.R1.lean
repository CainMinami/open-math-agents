import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1
import Mathlib

/-!
# Terras (1976) Mod 8192 (2^13) 2-Adic Stopping-Time Elimination Reduction

Reduces `CollatzConjecture.collatz_conjecture.R1.H1.R3.H2.R1.H1` by lifting Terras 2-adic parity
periodicity (`T^[i] n % 2 = T^[i] (n % 2^m) % 2` for `i < m`) from `m = 10` (mod 1024) to
`m = 13` (mod 8192) inline, eliminating 145 of the 512 surviving `S10` residue classes mod 8192
(28.32% of remaining classes, raising total 2-adic stopping-time elimination to 7825 / 8192 =
95.52% of all natural numbers) via finite sieve `H2`.
-- Source: https://github.com/vcheckk/open-math-agents/blob/main/reductions/CollatzConjecture.collatz_conjecture.R1.H1.R3.H2.R1.lean
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1_H1_R1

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

private lemma shortcut_ones_mod_8192 (n d : ℕ) (hd : d ≤ 13) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    ((Finset.range d).filter fun i => T^[i] n % 2 = 1).card =
      ((Finset.range d).filter fun i => T^[i] (n % 8192) % 2 = 1).card := by
  intro T
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hilt : i < 13 := lt_of_lt_of_le (Finset.mem_range.mp hi) hd
  have hpar := shortcut_iter_parity_mod 13 i n hilt
  change T^[i] n % 2 = T^[i] (n % 2 ^ 13) % 2 at hpar
  have h8192 : 2 ^ 13 = 8192 := by norm_num
  rw [h8192] at hpar
  rw [hpar]

/-- On arbitrarily high dyadic shells, every strictly expanding shortcut Collatz trajectory whose
starting value lies in the 367 surviving Terras residue classes mod 8192 (`n % 1024 ∈ S10` and
`n % 8192 ∉ E13`) accumulates a reciprocal multiplier sum exceeding `31^m` in finite time. -/
def H1 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let S10 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]
  let E13 : List ℕ := [191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159]
  ∀ M : ℕ, ∃ m ≥ M, ∀ n : ℕ, 32 ^ m ≤ n → n < 2 * 32 ^ m →
    n % 1024 ∈ S10 → n % 8192 ∉ E13 →
    (∀ d : ℕ, 0 < d → 2 ^ d < 3 ^ ((Finset.range d).filter fun i => T^[i] n % 2 = 1).card) →
    ∃ k : ℕ, (31 : ℚ) ^ m < ∑ i ∈ Finset.range k,
      (2 : ℚ) ^ i / 3 ^ ((Finset.range i).filter fun j => T^[j] n % 2 = 1).card

/-- Terras (1976) finite 2-adic stopping-time sieve mod 8192: every one of the 145 residues
`r ∈ E13` has a stopping-time witness `0 < d ≤ 13` with `3^ones(d, r) ≤ 2^d`, eliminating
145 / 512 = 28.32% of the remaining `S10` residue classes mod 8192. -/
def H2 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let E13 : List ℕ := [191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159]
  ∀ r ∈ E13, ∃ d : ℕ, 0 < d ∧ d ≤ 13 ∧
    3 ^ ((Finset.range d).filter fun i => T^[i] r % 2 = 1).card ≤ 2 ^ d

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1.H1 := by
  intro hShell hElim M
  obtain ⟨m, hm, hRun⟩ := hShell M
  refine ⟨m, hm, fun n hlo hhi hmem hexp => ?_⟩
  have hnot : n % 8192 ∉ [191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] := by
    intro hE
    obtain ⟨d, hd0, hd13, hle⟩ := hElim (n % 8192) hE
    have hcard := shortcut_ones_mod_8192 n d hd13
    have hlt := hexp d hd0
    rw [hcard] at hlt
    exact absurd hlt (not_lt.mpr hle)
  exact hRun n hlo hhi hmem hnot hexp

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1_H1_R1
