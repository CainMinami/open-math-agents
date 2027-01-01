import OMAStatements.S_arxiv_2304_02043_c2
import Mathlib

namespace Lor2304

open OMA.S_arxiv_2304_02043_c2

lemma form_eq (p : Exponent 2 → ℝ) (α : Exponent 2) (x y : Fin 2 → ℝ) :
    normalizedHessianForm p α x y =
      x 0 * p (α + Finsupp.single 0 1 + Finsupp.single 0 1) * y 0 +
      x 0 * p (α + Finsupp.single 0 1 + Finsupp.single 1 1) * y 1 +
      x 1 * p (α + Finsupp.single 0 1 + Finsupp.single 1 1) * y 0 +
      x 1 * p (α + Finsupp.single 1 1 + Finsupp.single 1 1) * y 1 := by
  have h : α + Finsupp.single 1 1 + Finsupp.single 0 1 =
      α + Finsupp.single 0 1 + Finsupp.single 1 1 := add_right_comm _ _ _
  simp only [normalizedHessianForm, Fin.sum_univ_two, h]
  ring

/-- The two-by-two case: a, c ≥ 0. -/
lemma two (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∀ x y : Fin 2 → ℝ,
        x 0 * a * y 0 + x 0 * b * y 1 + x 1 * b * y 0 + x 1 * c * y 1 = 0 →
        x 0 * a * x 0 + x 0 * b * x 1 + x 1 * b * x 0 + x 1 * c * x 1 ≤ 0 ∨
        y 0 * a * y 0 + y 0 * b * y 1 + y 1 * b * y 0 + y 1 * c * y 1 ≤ 0) ↔
      a * c ≤ b ^ 2 := by
  constructor
  · intro H
    by_contra hlt
    push_neg at hlt
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have ha0 : 0 < a := by
      rcases lt_or_eq_of_le ha with h | h
      · exact h
      · rw [← h] at hlt; linarith
    have := H ![1, 0] ![-b, a] (by simp; ring)
    simp at this
    rcases this with h | h
    · linarith
    · nlinarith [mul_pos ha0 (sub_pos.mpr hlt)]
  · intro hle x y hxy
    by_contra hneg
    push_neg at hneg
    obtain ⟨h1, h2⟩ := hneg
    have gram : (x 0 * a * x 0 + x 0 * b * x 1 + x 1 * b * x 0 + x 1 * c * x 1) *
        (y 0 * a * y 0 + y 0 * b * y 1 + y 1 * b * y 0 + y 1 * c * y 1) -
        (x 0 * a * y 0 + x 0 * b * y 1 + x 1 * b * y 0 + x 1 * c * y 1) ^ 2 =
        (a * c - b ^ 2) * (x 0 * y 1 - x 1 * y 0) ^ 2 := by ring
    rw [hxy] at gram
    have hp := mul_pos h1 h2
    have hq : (a * c - b ^ 2) * (x 0 * y 1 - x 1 * y 0) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith

end Lor2304

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_02043_c2.main := by
  intro p α hp
  simp only [Lor2304.form_eq]
  exact Lor2304.two _ _ _ (hp _) (hp _)
