import OMAReductions.R_oeis_a088995_R1
import Mathlib

/-!
A lower bound for distances to integers follows from two one-sided
statements about digits in the decimal expansion of the square root of ten.
The next nonzero digit gives a gap above a lower integer. The next digit
different from nine gives a gap below an upper integer. Both conditions
can be stated using natural number arithmetic alone.
-/

namespace OMA.R_oeis_a088995_R1_H2_R1
open Real Filter

/-- Integer square roots recover all decimal truncations. -/
def H1 : Prop :=
  ∀ n : ℕ, let a := Nat.sqrt (10^(2*n+1))
    (a:ℝ) ≤ 10^n * sqrt 10 ∧ 10^n * sqrt 10 < (a:ℝ)+1

/-- A digit test giving two different one-sided separation bounds. -/
def H2 : Prop :=
  ∀ (x : ℝ) (m a j : ℕ), 0 < j →
    (a:ℝ) ≤ 10^j*x → 10^j*x < (a:ℝ)+1 →
    (m ≤ x → a % 10 ≠ 0 → 1 ≤ 10^j*|x-m|) ∧
    (x < m → a % 10 ≠ 9 → 1 ≤ 10^j*|x-m|)

/-- Exclude long strings of zeroes using only integer square roots. -/
def H3 : Prop :=
  ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, 0 < j ∧ 10^j ≤ (Nat.log 10 n)^c ∧
    Nat.sqrt (10^(2*(n+j)+1)) % 10 ≠ 0

/-- Exclude long strings of nines independently. -/
def H4 : Prop :=
  ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, 0 < j ∧ 10^j ≤ (Nat.log 10 n)^d ∧
    Nat.sqrt (10^(2*(n+j)+1)) % 10 ≠ 9

lemma logN (n : ℕ) (hn : 0 < n) : (Nat.log 10 n : ℝ) ≤ log ((n:ℝ)+1) := by
  have hb : (10:ℝ)^(Nat.log 10 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 10 hn.ne'
  have hs := log_le_log (by positivity) (hb.trans (le_add_of_nonneg_right zero_le_one))
  rw [log_pow] at hs
  exact (le_mul_of_one_le_right (by positivity) OMA.R_oeis_a088995_R1.tens.1.le).trans hs

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088995_R1.H2 := by
  rintro root digit ⟨c,hc⟩ ⟨d,hd⟩
  refine ⟨max c d,?_⟩
  filter_upwards [hc,hd,eventually_ge_atTop 10] with n hn0 hn9 hn
  intro m
  have hlog : 1 ≤ log ((n:ℝ)+1) := by
    have h : (10:ℝ) ≤ n := by exact_mod_cast hn
    exact OMA.R_oeis_a088995_R1.tens.1.le.trans (log_le_log (by norm_num) (by linarith))
  have hs (e j : ℕ) (he : e ≤ max c d) (hj : 10^j ≤ (Nat.log 10 n)^e) :
      (10:ℝ)^j ≤ log ((n:ℝ)+1)^(max c d) := calc
    _ ≤ (Nat.log 10 n : ℝ)^e := by exact_mod_cast hj
    _ ≤ log ((n:ℝ)+1)^e := by gcongr; exact logN n (by omega)
    _ ≤ _ := pow_le_pow_right₀ hlog he
  have test (j : ℕ) (hj : 0 < j) :=
    digit (10^n * sqrt 10) m (Nat.sqrt (10^(2*(n+j)+1))) j hj
      (by rw [← mul_assoc,← pow_add,add_comm j]; exact (root (n+j)).1)
      (by rw [← mul_assoc,← pow_add,add_comm j]; exact (root (n+j)).2)
  rcases le_or_gt (m:ℝ) (10^n * sqrt 10) with h|h
  · obtain ⟨j,hj,hsj,ha⟩ := hn0
    exact ((test j hj).1 h ha).trans
      (mul_le_mul_of_nonneg_right (hs c j (le_max_left _ _) hsj) (abs_nonneg _))
  · obtain ⟨j,hj,hsj,ha⟩ := hn9
    exact ((test j hj).2 h ha).trans
      (mul_le_mul_of_nonneg_right (hs d j (le_max_right _ _) hsj) (abs_nonneg _))

end OMA.R_oeis_a088995_R1_H2_R1