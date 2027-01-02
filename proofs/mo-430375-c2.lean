import OMAStatements.S_mo_430375_c2
import Mathlib

namespace MO430375D

open MeasureTheory Set

lemma not_int {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hv : volume s = ⊤)
    (h1 : ∀ x ∈ s, 1 ≤ f x) (hf : Integrable f) : False := by
  have hon : IntegrableOn f s := hf.integrableOn
  have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) s := by
    refine Integrable.mono' hon aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    have := h1 x hx
    simp only [norm_one]
    exact this
  rw [integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · simp at h2
  · rw [hv] at h2; exact lt_irrefl _ h2

end MO430375D

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_430375_c2.main := by
  intro a b
  constructor
  · intro hf
    by_contra hne
    have key : ∃ s : Set ℝ, MeasurableSet s ∧ volume s = ⊤ ∧
        ∀ x ∈ s, 1 ≤ Real.exp (a * x ^ 2 + b * x ^ 3) := by
      rcases lt_trichotomy b 0 with hb | hb | hb
      · refine ⟨Iic (min 0 (-a / b)), measurableSet_Iic, Real.volume_Iic, ?_⟩
        intro x hx
        simp only [mem_Iic, le_min_iff] at hx
        rw [Real.one_le_exp_iff]
        have h1 : a + b * x ≥ 0 := by
          have : b * x ≥ b * (-a / b) := by nlinarith [hx.2]
          have e : b * (-a / b) = -a := by field_simp [hb.ne]
          linarith
        nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) h1]
      · subst hb
        have ha : 0 ≤ a := by
          by_contra h; exact hne ⟨rfl, lt_of_not_ge h⟩
        refine ⟨univ, MeasurableSet.univ, Real.volume_univ, ?_⟩
        intro x _
        rw [Real.one_le_exp_iff]
        nlinarith [sq_nonneg x]
      · refine ⟨Ici (max 0 (-a / b)), measurableSet_Ici, Real.volume_Ici, ?_⟩
        intro x hx
        simp only [mem_Ici, max_le_iff] at hx
        rw [Real.one_le_exp_iff]
        have h1 : a + b * x ≥ 0 := by
          have : b * x ≥ b * (-a / b) := by nlinarith [hx.2]
          have e : b * (-a / b) = -a := by field_simp [hb.ne]
          linarith
        nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) h1]
    obtain ⟨s, hs, hv, h1⟩ := key
    exact MO430375D.not_int hs hv h1 hf
  · rintro ⟨rfl, ha⟩
    have := integrable_exp_neg_mul_sq (b := -a) (by linarith)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    congr 1
    ring
