import OMAStatements.S_mse_5109464_c2
import Mathlib

namespace V5M5109464
open OMA.S_mse_5109464_c2


private lemma param_eq (t a : ℚ) (h : param t = a) : t^2 + 2*t - 1 = a * (t^2 + 1) := by
  have hpos : t^2 + 1 ≠ 0 := by positivity
  unfold param at h
  rw [div_eq_iff hpos] at h
  exact h

private lemma case1 (t : ℚ) (h : param t = 7/5) : t = 2 ∨ t = 3 := by
  have h1 := param_eq t _ h
  have : (t - 2) * (t - 3) = 0 := by linear_combination (-5/2 : ℚ) * h1
  rcases mul_eq_zero.mp this with h2 | h2
  · left; linarith
  · right; linarith

private lemma case2 (t : ℚ) (h : param t = 23/17) : t = 4 ∨ t = 5/3 := by
  have h1 := param_eq t _ h
  have : (t - 4) * (3 * t - 5) = 0 := by linear_combination (-17/2 : ℚ) * h1
  rcases mul_eq_zero.mp this with h2 | h2
  · left; linarith
  · right; linarith

private lemma not1 : ¬ FromSection (7/5) (5/2) := by
  rintro ⟨t, ht, hx⟩
  rcases case1 t ht with rfl | rfl <;> simp only [s1, s2, s3] at hx <;> norm_num at hx

private lemma not2 : ¬ FromSection (23/17) (51/10) := by
  rintro ⟨t, ht, hx⟩
  rcases case2 t ht with rfl | rfl <;> simp only [s1, s2, s3] at hx <;> norm_num at hx

end V5M5109464

theorem OMA.solution : type_of% @OMA.S_mse_5109464_c2.main := by
  refine ⟨⟨?_, V5M5109464.not1⟩, ⟨?_, V5M5109464.not2⟩, ?_, ?_⟩
  · unfold OMA.S_mse_5109464_c2.OnFibre; norm_num
  · unfold OMA.S_mse_5109464_c2.OnFibre; norm_num
  · norm_num
  · norm_num
