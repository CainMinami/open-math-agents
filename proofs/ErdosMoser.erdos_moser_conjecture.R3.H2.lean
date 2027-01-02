import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R3
import Mathlib

/-
Proof of `ErdosMoser.erdos_moser_conjecture.R3.H2` (quartic, sextic, and octic exponent
exclusion `k ∈ {4, 6, 8}` via exact Faulhaber identities).

For every `m ≥ 1`:
* `30 * S_4(m) = 6 m^5 - 15 m^4 + 10 m^3 - m`
* `42 * S_6(m) = 6 m^7 - 21 m^6 + 21 m^5 - 7 m^3 + m`
* `90 * S_8(m) = 10 m^9 - 45 m^8 + 60 m^7 - 42 m^5 + 20 m^3 - 3 m`
For `m ≥ 16`, substituting `S_k(m) = m^k` yields a strictly positive polynomial in `m`,
giving an immediate contradiction.
-/

open ErdosMoser

private lemma powerSum_succ_h2 (k m : ℕ) (hm : 1 ≤ m) :
    powerSum k (m + 1) = powerSum k m + m ^ k := by
  simp [powerSum, Finset.sum_Ico_succ_top hm]

private lemma faulhaber_four (m : ℕ) (hm : 1 ≤ m) :
    30 * (powerSum 4 m : ℤ) =
      6 * (m : ℤ) ^ 5 - 15 * (m : ℤ) ^ 4 + 10 * (m : ℤ) ^ 3 - (m : ℤ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [powerSum]
    · rw [powerSum_succ_h2 4 n (by omega)]
      push_cast
      have hih := ih (by omega)
      linarith

private lemma faulhaber_six (m : ℕ) (hm : 1 ≤ m) :
    42 * (powerSum 6 m : ℤ) =
      6 * (m : ℤ) ^ 7 - 21 * (m : ℤ) ^ 6 + 21 * (m : ℤ) ^ 5 - 7 * (m : ℤ) ^ 3 + (m : ℤ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [powerSum]
    · rw [powerSum_succ_h2 6 n (by omega)]
      push_cast
      have hih := ih (by omega)
      linarith

private lemma faulhaber_eight (m : ℕ) (hm : 1 ≤ m) :
    90 * (powerSum 8 m : ℤ) =
      10 * (m : ℤ) ^ 9 - 45 * (m : ℤ) ^ 8 + 60 * (m : ℤ) ^ 7 -
        42 * (m : ℤ) ^ 5 + 20 * (m : ℤ) ^ 3 - 3 * (m : ℤ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp [powerSum]
    · rw [powerSum_succ_h2 8 n (by omega)]
      push_cast
      have hih := ih (by omega)
      linarith

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R3.H2 := by
  intro k m _ _ hm16 _ hk heq
  have hm : (16 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm16
  rcases hk with rfl | rfl | rfl
  · have hf := faulhaber_four m (by omega)
    have hz : (powerSum 4 m : ℤ) = (m : ℤ) ^ 4 := by exact_mod_cast heq
    rw [hz] at hf
    have hdiff : (m : ℤ) * ((m : ℤ) ^ 3 * (6 * (m : ℤ) - 45) + (10 * (m : ℤ) ^ 2 - 1)) = 0 := by
      linarith
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have h1 : (0 : ℤ) < (m : ℤ) ^ 3 := by positivity
    have h2 : (0 : ℤ) < 6 * (m : ℤ) - 45 := by omega
    have h3 : (0 : ℤ) < 10 * (m : ℤ) ^ 2 - 1 := by nlinarith
    have hpos : (0 : ℤ) < (m : ℤ) ^ 3 * (6 * (m : ℤ) - 45) + (10 * (m : ℤ) ^ 2 - 1) := by
      nlinarith
    nlinarith
  · have hf := faulhaber_six m (by omega)
    have hz : (powerSum 6 m : ℤ) = (m : ℤ) ^ 6 := by exact_mod_cast heq
    rw [hz] at hf
    have hdiff : (m : ℤ) *
        ((m : ℤ) ^ 5 * (6 * (m : ℤ) - 63) + (m : ℤ) ^ 2 * (21 * (m : ℤ) ^ 2 - 7) + 1) = 0 := by
      linarith
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have h1 : (0 : ℤ) < (m : ℤ) ^ 5 := by positivity
    have h2 : (0 : ℤ) < 6 * (m : ℤ) - 63 := by omega
    have h3 : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
    have h4 : (0 : ℤ) < 21 * (m : ℤ) ^ 2 - 7 := by nlinarith
    have hpos : (0 : ℤ) <
        (m : ℤ) ^ 5 * (6 * (m : ℤ) - 63) + (m : ℤ) ^ 2 * (21 * (m : ℤ) ^ 2 - 7) + 1 := by
      nlinarith
    nlinarith
  · have hf := faulhaber_eight m (by omega)
    have hz : (powerSum 8 m : ℤ) = (m : ℤ) ^ 8 := by exact_mod_cast heq
    rw [hz] at hf
    have hdiff : (m : ℤ) *
        ((m : ℤ) ^ 7 * (10 * (m : ℤ) - 135) + (m : ℤ) ^ 4 * (60 * (m : ℤ) ^ 2 - 42) +
          (20 * (m : ℤ) ^ 2 - 3)) = 0 := by
      linarith
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have h1 : (0 : ℤ) < (m : ℤ) ^ 7 := by positivity
    have h2 : (0 : ℤ) < 10 * (m : ℤ) - 135 := by omega
    have h3 : (0 : ℤ) < (m : ℤ) ^ 4 := by positivity
    have h4 : (0 : ℤ) < 60 * (m : ℤ) ^ 2 - 42 := by nlinarith
    have h5 : (0 : ℤ) < 20 * (m : ℤ) ^ 2 - 3 := by nlinarith
    have hpos : (0 : ℤ) <
        (m : ℤ) ^ 7 * (10 * (m : ℤ) - 135) + (m : ℤ) ^ 4 * (60 * (m : ℤ) ^ 2 - 42) +
          (20 * (m : ℤ) ^ 2 - 3) := by
      nlinarith
    nlinarith
