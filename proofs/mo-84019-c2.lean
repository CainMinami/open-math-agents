import OMAStatements.S_mo_84019_c2
import Mathlib

namespace W4P84019

lemma arch_eq (x : ℝ) : OMA.S_mo_84019_c2.arch x = Real.arcosh x := rfl

lemma arch_cosh (y : ℝ) : OMA.S_mo_84019_c2.arch (Real.cosh y) = |y| := by
  rw [arch_eq, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg y)]

lemma arch_integral (x : ℝ) (hx : 1 ≤ x) :
    OMA.S_mo_84019_c2.arch x = ∫ t in (1 : ℝ)..x, 1 / Real.sqrt (t ^ 2 - 1) := by
  have hcont : ContinuousOn Real.arcosh (Set.Icc 1 x) :=
    Real.continuousOn_arcosh.mono Set.Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Set.Ioo 1 x,
      HasDerivAt Real.arcosh ((fun s : ℝ => 1 / Real.sqrt (s ^ 2 - 1)) t) t := by
    intro t ht
    simpa only [one_div] using Real.hasDerivAt_arcosh (Set.mem_Ioi.mpr ht.1)
  have hint : IntervalIntegrable (fun s : ℝ => 1 / Real.sqrt (s ^ 2 - 1)) MeasureTheory.volume 1 x := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := Real.arcosh) ?_ ?_ ?_
    · rwa [Set.uIcc_of_le hx]
    · intro t ht
      rw [min_eq_left hx, max_eq_right hx] at ht
      exact hderiv t ht
    · intro t _
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hderiv hint, arch_eq,
    Real.arcosh_zero, sub_zero]

lemma arch_mono : StrictMonoOn OMA.S_mo_84019_c2.arch (Set.Ici 1) := by
  intro a ha b hb hab
  rw [arch_eq, arch_eq]
  exact Real.strictMonoOn_arcosh (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos ha))
    (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos hb)) hab

end W4P84019

theorem OMA.solution : type_of% @OMA.S_mo_84019_c2.main :=
  ⟨W4P84019.arch_cosh, W4P84019.arch_integral, W4P84019.arch_mono⟩
