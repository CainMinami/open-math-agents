import OMAStatements.S_arxiv_1908_02259_c2
import Mathlib

namespace W04

lemma upper (r : ℝ) (_hr : 0 < r) : dimH (Metric.sphere (0 : ℂ) r) ≤ 1 := by
  have hsub : Metric.sphere (0 : ℂ) r ⊆
      Set.range (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨Complex.arg z, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    exact this
  have hcd : ContDiff ℝ 1 (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    apply ContDiff.mul contDiff_const
    apply Complex.contDiff_exp.comp
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  calc dimH (Metric.sphere (0 : ℂ) r)
      ≤ dimH (Set.range (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
        dimH_mono hsub
    _ ≤ Module.finrank ℝ ℝ := hcd.dimH_range_le
    _ = 1 := by simp

lemma lower (r : ℝ) (hr : 0 < r) : 1 ≤ dimH (Metric.sphere (0 : ℂ) r) := by
  have hsub : Set.Icc (-r) r ⊆ Complex.re '' Metric.sphere (0 : ℂ) r := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hy : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith
    refine ⟨⟨x, Real.sqrt (r ^ 2 - x ^ 2)⟩, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
    simp only
    rw [Real.sq_sqrt hy]
    have : x ^ 2 + (r ^ 2 - x ^ 2) = r ^ 2 := by ring
    rw [this, Real.sqrt_sq hr.le]
  have hI : dimH (Set.Icc (-r) r) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Icc]
      exact ⟨0, by constructor <;> linarith⟩
  have hlip : LipschitzWith 1 Complex.re := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simp only [NNReal.coe_one, one_mul, Complex.dist_eq, Real.dist_eq]
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  calc (1 : ENNReal) = dimH (Set.Icc (-r) r) := hI.symm
    _ ≤ dimH (Complex.re '' Metric.sphere (0 : ℂ) r) := dimH_mono hsub
    _ ≤ dimH (Metric.sphere (0 : ℂ) r) := hlip.dimH_image_le _

end W04

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259_c2.main := by
  intro r hr
  exact le_antisymm (W04.upper r hr) (W04.lower r hr)
