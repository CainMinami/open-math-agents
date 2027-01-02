import OMAStatements.S_arxiv_2609_30437_c2
import Mathlib

namespace OMA.P_arxiv_2609_30437_c2

open OMA.S_arxiv_2609_30437_c2 MeasureTheory

/-- An analytic function that is 1 on [-1, 1] is 1 everywhere, so it cannot vanish at 3. -/
theorem no_analytic_cutoff : ¬ ∃ χ : ℝ → ℝ, IsAnalyticCutoff χ := by
  rintro ⟨χ, -, hs, -, hone, hz⟩
  have h := congrFun (hs.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const
    (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
      fun x hx => hone x (abs_lt.2 hx).le)) 3
  simp [hz 3 (by norm_num)] at h

/-- The smooth transition of Mathlib, run through (4 - x ^ 2) / 3, is a cutoff. -/
theorem cutoff_exists : ∃ χ : ℝ → ℝ, IsCutoff χ := by
  refine ⟨fun x => Real.smoothTransition ((4 - x ^ 2) / 3), ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro n
    exact (Real.smoothTransition.contDiff (n := (n : ℕ∞))).comp
      (((contDiff_const).sub ((contDiff_id).pow 2)).div_const 3)
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    refine Real.smoothTransition.one_of_one_le ?_
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    linarith
  · intro x hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hx2 : (4 : ℝ) ≤ x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    linarith

/-- A longer time interval carries the larger space-time measure, hence the larger constant. -/
theorem crit_mono (χ : ℝ → ℝ) (N : ℕ) (T T' : ℝ) (hTT : T ≤ T') :
    crit χ N T ≤ crit χ N T' := by
  refine sSup_le ?_
  rintro y ⟨f, hf, hf1, rfl⟩
  refine le_sSup_of_le ⟨f, hf, hf1, rfl⟩ ?_
  refine eLpNorm_mono_measure _ ?_
  exact Measure.prod_mono (Measure.restrict_mono (Set.Ico_subset_Ico le_rfl hTT) le_rfl) le_rfl

end OMA.P_arxiv_2609_30437_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30437_c2.main :=
  ⟨OMA.P_arxiv_2609_30437_c2.no_analytic_cutoff, OMA.P_arxiv_2609_30437_c2.cutoff_exists,
    OMA.P_arxiv_2609_30437_c2.crit_mono⟩
