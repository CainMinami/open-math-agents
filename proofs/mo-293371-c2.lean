import OMAStatements.S_mo_293371_c2
import Mathlib

namespace W0_293371

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sqrt2_lb : (1.4 : ℝ) ≤ Real.sqrt 2 := by
  nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [sqrt2_sq, Real.sqrt_nonneg 2]

end W0_293371

theorem OMA.solution : type_of% @OMA.S_mo_293371_c2.main := by
  have hs := W0_293371.sqrt2_sq
  have hlb := W0_293371.sqrt2_lb
  have hlt := W0_293371.sqrt2_lt_two
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hx2
    have h2x : (2 : ℝ) - x ≠ 0 := by nlinarith
    constructor
    · have hd : HasDerivAt (fun y : ℝ => y / (2 - y))
          ((1 * (2 - x) - x * (0 - 1)) / (2 - x) ^ 2) x :=
        (hasDerivAt_id x).div ((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)) h2x
      have : (1 * (2 - x) - x * (0 - 1)) / (2 - x) ^ 2 = 2 / (2 - x) ^ 2 := by ring_nf
      rwa [this] at hd
    · have hpos : 0 < (2 - x) ^ 2 := by positivity
      rw [le_div_iff₀ hpos]
      nlinarith
  · intro x y hx hx2 hy hy2
    have hfx : OMA.S_mo_293371_c2.f x = x / (2 - x) := by
      simp [OMA.S_mo_293371_c2.f, not_le.mpr hx2]
    have hfy : OMA.S_mo_293371_c2.f y = y / (2 - y) := by
      simp [OMA.S_mo_293371_c2.f, not_le.mpr hy2]
    have h2x : (0 : ℝ) < 2 - x := by linarith
    have h2y : (0 : ℝ) < 2 - y := by linarith
    have hD : (0 : ℝ) < (2 - x) * (2 - y) := mul_pos h2x h2y
    have key : x / (2 - x) - y / (2 - y) = 2 * (x - y) / ((2 - x) * (2 - y)) := by
      field_simp; ring
    rw [hfx, hfy, key, abs_div, abs_of_pos hD, le_div_iff₀ hD]
    have habs : |2 * (x - y)| = 2 * |x - y| := by
      rw [abs_mul]; norm_num
    rw [habs]
    have hxy : 0 ≤ |x - y| := abs_nonneg _
    have hDle : 5 * ((2 - x) * (2 - y)) ≤ 2 := by nlinarith
    nlinarith
  · intro x hx
    rcases le_or_gt 2 x with h2 | h2
    · simp only [OMA.S_mo_293371_c2.f, if_pos h2]
      intro hcon
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have ht : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
      nlinarith [Real.sqrt_nonneg x]
    · simp only [OMA.S_mo_293371_c2.f, if_neg (not_le.mpr h2)]
      intro hcon
      have h2x : (0 : ℝ) < 2 - x := by linarith
      have : x = x * (2 - x) := by
        field_simp at hcon; linarith [hcon]
      nlinarith
