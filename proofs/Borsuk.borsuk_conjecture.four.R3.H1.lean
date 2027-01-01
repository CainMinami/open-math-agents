import OMAReductions.R_Borsuk_borsuk_conjecture_four_R3
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Scale back the entire cover by the original diameter. -/
-- Credit: @sashaMSU
open Metric Set
open scoped Pointwise

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_four_R3.H1 := by
  intro unit s hb hn
  let d := (ediam s).toReal
  have ht := isBounded_iff_ediam_ne_top.mp hb
  have hz := (ediam_pos_iff.mpr hn).ne'
  have hd : 0 < d := ENNReal.toReal_pos hz ht
  have he : ENNReal.ofReal d = ediam s := ENNReal.ofReal_toReal ht
  have scale : ediam (d⁻¹ • s) = 1 := by
    rw [ediam_smul₀, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_nnreal_eq,
      coe_nnnorm, Real.norm_of_nonneg (inv_pos.mpr hd).le, ENNReal.ofReal_inv_of_pos hd, he]
    exact ENNReal.inv_mul_cancel hz ht
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 4) => d⁻¹ • x) := by
    intro x y h
    simpa only [smul_inv_smul₀ hd.ne'] using congrArg (fun z => d • z) h
  obtain ⟨c,hc,hs⟩ := unit _ (hb.smul₀ d⁻¹) (hn.image hinj) scale
  refine ⟨fun i => d • c i, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc ⟨x,hx,rfl⟩)
    exact mem_iUnion.mpr ⟨i,d⁻¹ • x,hi,smul_inv_smul₀ hd.ne' x⟩
  · intro i
    have h := ENNReal.mul_lt_mul_right hz ht (hs i)
    rw [scale, mul_one] at h
    rw [ediam_smul₀, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_nnreal_eq,
      coe_nnnorm, Real.norm_of_nonneg hd.le, he]
    exact h

