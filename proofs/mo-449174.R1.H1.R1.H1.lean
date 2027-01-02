import OMAReductions.R_mo_449174_R1_H1_R1

open Set MeasureTheory
open OMA.S_mo_449174

theorem OMA.solution : OMA.R_mo_449174_R1_H1_R1.H1 := by
  intro A g μ _ hg hμ W hW ⟨x, hxW⟩
  have hx : x ∈ (A x).source := hg.1 x
  set e := A x with he
  -- an open set in the chart around `e x`
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
  have hz0 : e x ∈ e.target ∩ e.symm ⁻¹' W := by
    refine ⟨e.map_source hx, ?_⟩
    simp only [mem_preimage, e.left_inv hx]
    exact hxW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT (e x) hz0
  set B := Metric.ball (e x) (r / 2) with hB
  have hcb : Metric.closedBall (e x) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hBsub : B ⊆ e.target ∩ e.symm ⁻¹' W := Metric.ball_subset_closedBall.trans hcb
  set U := e.source ∩ e ⁻¹' B with hU
  have hUopen : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
  have hUW : U ⊆ W := by
    intro y ⟨hys, hyB⟩
    have := (hBsub hyB).2
    simp only [mem_preimage, e.left_inv hys] at this
    exact this
  have himg : e '' U = B := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hyB⟩, rfl⟩
      exact hyB
    · intro hz
      have hzt := (hBsub hz).1
      refine ⟨e.symm z, ⟨e.map_target hzt, ?_⟩, e.right_inv hzt⟩
      show e (e.symm z) ∈ B
      rw [e.right_inv hzt]
      exact hz
  have hval := hμ x U hUopen.measurableSet (fun y hy => hy.1)
  rw [← he, himg] at hval
  -- continuity of the density on the chart target
  have hcont : ContinuousOn (fun z => Real.sqrt (g x z).det) e.target := by
    have hm : ContinuousOn (fun z => g x z) e.target := by
      apply continuousOn_pi.mpr
      intro i
      apply continuousOn_pi.mpr
      intro j
      exact ((hg.2.1 x i j).continuousOn)
    exact Real.continuous_sqrt.comp_continuousOn
      ((continuous_id.matrix_det).comp_continuousOn hm)
  have hpos : ∀ z ∈ e.target, 0 < Real.sqrt (g x z).det := fun z hz =>
    Real.sqrt_pos.mpr (hg.2.2.1 x z hz).det_pos
  have hint : IntegrableOn (fun z => Real.sqrt (g x z).det) B := by
    have : IntegrableOn (fun z => Real.sqrt (g x z).det) (Metric.closedBall (e x) (r / 2))
        volume :=
      (hcont.mono (fun z hz => (hcb hz).1)).integrableOn_compact
        (isCompact_closedBall (e x) (r / 2))
    exact this.mono_set Metric.ball_subset_closedBall
  have hI : 0 < ∫ z in B, Real.sqrt (g x z).det := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _)) hint]
    have : Function.support (fun z => Real.sqrt (g x z).det) ∩ B = B := by
      apply inter_eq_right.mpr
      intro z hz
      exact (hpos z (hBsub hz).1).ne'
    rw [this]
    exact Metric.measure_ball_pos _ _ (by linarith)
  calc (0 : ℝ) < μ.real U := by rw [hval]; exact hI
    _ ≤ μ.real W := measureReal_mono hUW
