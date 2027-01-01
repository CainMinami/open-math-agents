import OMAReductions.R_oeis_a393273_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a393273.R1.H2.R1.H2.R1.H2.R1.H1
-- by @qwe75983: https://github.com/lefttosolve2/open-math-agents/pull/409377
-- That proof itself names:
--   Credit: @qwe75983 with OpenAI Codex
--   Source: @chenran818's prime-gap condition in R1. A desk note by

-- Step oeis-a393273.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Adapted from the proof of oeis-a393273.R1.H2.R1.H2.R1.H2.R1.H1
-- (Credit: @qwe75983 with OpenAI Codex; source @chenran818's prime-gap condition
-- in R1; @Allknowingroger's desk note), with the band moved to 1713 <= n <= 3424:
-- the covering list runs to 60000, the landmark modulus to 250, the gap bound to 489.

namespace PrimeGap3424

open Nat

/-- A bound for the indices, independent of the gap certificate. -/
lemma count_bound : 3425 < primeCounting 60000 := by
  have h := (Chebyshev.psi_ge 60000).trans (Chebyshev.psi_le_primeCounting_mul_log 60000)
  have b : Real.log (60000 : ℝ) ≤ 16 * Real.log 2 := by
    have g := Real.log_le_log (by norm_num : (0 : ℝ) < 60000)
      (show (60000 : ℝ) ≤ 2 ^ 16 by norm_num)
    rw [Real.log_pow] at g
    exact_mod_cast g
  have c : Real.log (60000 + 1 : ℝ) ≤ 16 * Real.log 2 := by
    have g := Real.log_le_log (by norm_num : (0 : ℝ) < 60000 + 1)
      (show (60000 + 1 : ℝ) ≤ 2 ^ 16 by norm_num)
    rw [Real.log_pow] at g
    exact_mod_cast g
  by_contra! he
  have hle : (primeCounting 60000 : ℝ) ≤ 3425 := by exact_mod_cast he
  push_cast at h
  have e := mul_le_mul hle b (Real.log_nonneg (by norm_num)) (by norm_num)
  linarith only [h, c, e, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- Above 250, coprimality with 250! certifies primes below 251². -/
def landmark (p : ℕ) : Bool :=
  decide (250 < p ∧ p < 251^2) && (p.gcd (factorial 250) == 1)

lemma landmark_prime {p : ℕ} (h : landmark p = true) : p.Prime := by
  simp only [landmark, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, hg⟩ := h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ 250 := by nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
  rw [hg] at hd
  exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)

/-- Each landmark extends the covered interval to its immediate left. -/
def covers (lo : ℕ) : List ℕ → Bool
  | [] => decide (60000 < lo)
  | p :: ps => landmark p && decide (p ≤ lo + 489) && covers p ps

lemma covers_sound (lo : ℕ) (ps : List ℕ) (h : covers lo ps = true)
    (x : ℕ) (hl : lo ≤ x) (hu : x ≤ 60000) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x + 489 := by
  induction ps generalizing lo with
  | nil =>
    simp [covers] at h
    omega
  | cons p ps ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : x < p
    · exact ⟨p, landmark_prime h.1.1, e, h.1.2.trans (Nat.add_le_add_right hl _)⟩
    · exact ih p h.2 (le_of_not_gt e)

set_option maxRecDepth 4096 in
lemma next_bound (x : ℕ) (hu : x ≤ 60000) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x + 489 := by
  refine covers_sound 0
    [487, 971, 1459, 1933, 2417, 2903, 3391, 3877, 4363, 4831, 5309,
     5791, 6277, 6763, 7247, 7727, 8209, 8693, 9181, 9661, 10141, 10627,
     11113, 11597, 12073, 12553, 13037, 13523, 14011, 14489, 14969, 15451, 15937,
     16421, 16903, 17389, 17863, 18341, 18803, 19289, 19777, 20261, 20749, 21227,
     21713, 22193, 22679, 23167, 23633, 24121, 24593, 25073, 25561, 26041, 26513,
     26993, 27481, 27967, 28447, 28933, 29411, 29881, 30367, 30853, 31337, 31817,
     32303, 32789, 33247, 33721, 34183, 34667, 35153, 35617, 36097, 36583, 37061,
     37549, 38011, 38461, 38933, 39419, 39901, 40387, 40867, 41351, 41813, 42299,
     42787, 43271, 43759, 44221, 44701, 45181, 45667, 46153, 46639, 47123, 47609,
     48091, 48571, 49057, 49537, 50023, 50503, 50989, 51473, 51949, 52433, 52919,
     53407, 53891, 54377, 54851, 55339, 55823, 56311, 56783, 57271, 57751, 58237,
     58711, 59197, 59671, 60149]
    ?_ x (zero_le _) hu
  rfl

lemma gap (j : ℕ) (hj : j ≤ 3424) : nth Nat.Prime (j+2) - nth Nat.Prime (j+1) ≤ 489 := by
  have hs : j + 1 < count Nat.Prime 60001 :=
    lt_of_le_of_lt (show j + 1 ≤ 3425 by omega) count_bound
  have ht := Nat.nth_lt_of_lt_count hs
  obtain ⟨p, hp, hl, hr⟩ := next_bound (nth Nat.Prime (j+1)) (by omega)
  have hle : nth Nat.Prime (j+2) ≤ p := by
    have hlt : nth Nat.Prime (j+1) < nth Nat.Prime (count Nat.Prime p) := by
      rwa [Nat.nth_count hp]
    have hw := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt
    have hb := Nat.nth_monotone Nat.infinite_setOfPred_prime (show j+2 ≤ count Nat.Prime p from hw)
    rwa [Nat.nth_count hp] at hb
  omega

end PrimeGap3424

theorem OMA.solution : OMA.R_oeis_a393273_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h₁ h₂ j hj
  have hg := PrimeGap3424.gap j (hj.trans h₂)
  have hsmall : n.sqrt.sqrt ≤ 7 :=
    (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h₂)).trans (by norm_num)
  have hpos : 0 < n.sqrt.sqrt := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  refine le_trans (b := 244) (by omega) ?_
  rw [Nat.le_div_iff_mul_le hpos]
  omega
