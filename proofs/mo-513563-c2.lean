import OMAStatements.S_mo_513563_c2
import Mathlib

namespace W1_mo_513563

lemma log_three_halves_lt : Real.log (3 / 2) < 0.4056 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := 0.4056) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma key : Real.log (3 / 2) ≤ (2 - Real.sqrt 2) * Real.log 2 := by
  have hs : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hl := Real.log_two_gt_d9
  have h1 := log_three_halves_lt
  nlinarith

end W1_mo_513563

open W1_mo_513563 OMA.S_mo_513563_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_513563_c2.main := by
  refine ⟨?_, ?_⟩
  · intro a x ha ha1 hx
    have hpos : (0 : ℝ) < 1 - a := by linarith
    have h0 : avg 1 0 x = 0 := by simp [avg]
    have h1 : avg 1 a x = Real.log (1 - a) := by
      simp only [avg, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      have : (1 - a) ^ x ≠ 0 := (Real.rpow_pos_of_pos hpos x).ne'
      field_simp
    rw [h0, h1, Nat.cast_one, div_one, zero_sub, le_neg_iff_add_nonpos_left,
      ← Real.log_mul hpos.ne' (by linarith)]
    apply Real.log_nonpos (by nlinarith)
    nlinarith
  · intro x hx
    have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hx0 : 0 < x := by linarith
    have h1 : avg 2 1 x = 0 := by
      simp [avg, hI, Real.zero_rpow hx0.ne']
      norm_num
    have ht : Real.sqrt 2 ≤ (2 : ℝ) ^ x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    set t := (2 : ℝ) ^ x with htdef
    have h0 : avg 2 0 x = t * Real.log 2 / (1 + t) := by
      simp [avg, hI, htdef]
    rw [h0, h1, sub_zero]
    have hs0 : 0 < Real.sqrt 2 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htpos : 0 < 1 + t := by linarith
    rw [le_div_iff₀ htpos]
    have hk := key
    have e : (1 : ℝ) / ((2 : ℕ) : ℝ) + 1 = 3 / 2 := by norm_num
    rw [e]
    -- (2 - √2)(1 + t) ≤ t  since t ≥ √2
    have hfr : (2 - Real.sqrt 2) * (1 + t) ≤ t := by nlinarith
    have hlg : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    nlinarith
