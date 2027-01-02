import OMAStatements.S_mo_238590_c2

open OMA.S_mo_238590_c2

private theorem estimate {A B : Op} {w : ℂ} {M : ℝ} {s : Set ℂ}
    (hs : IsClosed s) (hr : ∀ u ∈ s, u ∈ resolventSet ℂ A)
    (hw : Leading B w) (hb : ‖B‖ ≤ M) (hm : w ∈ s) :
    1 ≤ peak A M s * ‖A - B‖ := by
  have hw' : w ∈ spectrum ℂ B := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact hw.1.mem_spectrum
  obtain ⟨x, hx⟩ := hw.1.exists_hasEigenvector
  let : Nontrivial H := ⟨x, 0, hx.2⟩
  have hball : w ∈ Metric.closedBall (0 : ℂ) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (spectrum.norm_le_norm_of_mem hw').trans hb
  have hc : ContinuousOn (fun u : ℂ => ‖resolvent A u‖)
      (Metric.closedBall 0 M ∩ s) := by
    intro u hu
    have hi := spectrum.mem_resolventSet_iff.mp (hr u hu.2)
    have hinv : ContinuousAt Ring.inverse (algebraMap ℂ Op u - A) :=
      NormedRing.inverse_continuousAt hi.unit
    have hf : ContinuousAt (fun v : ℂ => algebraMap ℂ Op v - A) u :=
      (continuous_algebraMap ℂ Op).continuousAt.sub continuousAt_const
    exact (hinv.comp (f := fun v : ℂ => algebraMap ℂ Op v - A) hf).norm.continuousWithinAt
  have hle : ‖resolvent A w‖ ≤ peak A M s :=
    le_csSup (((isCompact_closedBall (0 : ℂ) M).inter_right hs).bddAbove_image hc)
      ⟨w, ⟨hball, hm⟩, rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  by_contra! h
  rw [norm_sub_rev] at h
  have hu := isUnit_one_sub_of_norm_lt_one ((norm_mul_le (resolvent A w) (B - A)).trans_lt h)
  have ha := spectrum.mem_resolventSet_iff.mp (hr w hm)
  apply spectrum.mem_iff.mp hw'
  have he : (algebraMap ℂ Op w - A) * (1 - resolvent A w * (B - A)) =
      algebraMap ℂ Op w - B := by
    rw [mul_sub, mul_one, ← mul_assoc, resolvent, Ring.mul_inverse_cancel _ ha, one_mul]
    abel
  exact he ▸ ha.mul hu

private theorem directed {A B : Op} {z w : ℂ} {M ε : ℝ}
    (ha : IsCompactOperator A) (hz : Leading A z) (hw : Leading B w)
    (hb : ‖B‖ ≤ M) (he : 0 < ε) :
    (‖z‖ + ε ≤ ‖w‖ → 1 ≤ radial A z M ε * ‖A - B‖) ∧
    (‖z‖ ≤ ‖w‖ → ε ≤ ‖z - w‖ → ¬ tie A z ε →
      1 ≤ outerCap A z M ε * ‖A - B‖) := by
  constructor
  · intro h
    unfold radial
    refine estimate (isClosed_le continuous_const continuous_norm) ?_ hw hb h
    intro u hu
    change ‖z‖ + ε ≤ ‖u‖ at hu
    have hn : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hu)
    apply spectrum.notMem_iff.mp
    intro hspec
    have := hz.2 u ((ha.hasEigenvalue_iff_mem_spectrum hn).mpr hspec)
    linarith
  · intro h d ht
    unfold outerCap
    refine estimate ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)) ?_ hw hb ⟨h,d⟩
    intro u hu
    change ‖z‖ ≤ ‖u‖ ∧ ε ≤ ‖z - u‖ at hu
    have hn : u ≠ 0 := by
      rintro rfl
      simp only [norm_zero, sub_zero] at hu
      linarith [hu.1, hu.2]
    apply spectrum.notMem_iff.mp
    intro hspec
    exact ht ⟨u, ⟨(ha.hasEigenvalue_iff_mem_spectrum hn).mpr hspec,
      fun v hv => (hz.2 v hv).trans hu.1⟩, hu.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_238590_c2.main := by
  intro g h a T S _ _ _ ht hs n z w hz hw M ε hT hS he
  have f := directed ht.2.1 hz hw hS he
  have b := directed (hs n).2.1 hw hz hT he
  rw [norm_sub_rev (S n) T] at b
  constructor
  · intro d
    rcases le_abs.mp d with p | p
    · exact (b.1 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · exact (f.1 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro d
    by_cases t : tie T z ε
    · exact Or.inl t
    by_cases u : tie (S n) w ε
    · exact Or.inr (Or.inl u)
    right
    right
    rcases le_total ‖z‖ ‖w‖ with p | p
    · exact (f.2 p d t).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [norm_sub_rev] at d
      exact (b.2 p d u).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
