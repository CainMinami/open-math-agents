import OMAStatements.S_arxiv_1803_03469_c2
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469_c2.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ X e₁ e₂ hX h1 h2 i1 i2 i12
    rw [covariance_add_left hX h1 (hX.add h2), covariance_add_right hX hX h2,
      covariance_add_right h1 hX h2, i2.covariance_eq_zero hX h2,
      i12.covariance_eq_zero h1 h2, covariance_comm e₁ X, i1.covariance_eq_zero hX h1,
      covariance_self hX.aemeasurable]
    ring
  · intro s v hsv
    refine ⟨?_, variance_id_gaussianReal⟩
    rw [gaussianReal_conv_gaussianReal, add_zero, add_tsub_cancel_of_le hsv]
