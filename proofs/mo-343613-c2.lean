import OMAStatements.S_mo_343613_c2
import Mathlib

namespace FlatDisc
open OMA.S_mo_343613_c2 MeasureTheory Filter Topology
open scoped ContDiff

lemma embed {n p : ℕ} (h : n ≤ p) : Nonempty (E n →ₗᵢ[ℝ] E p) := by
  let v := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let f : E n →ₗ[ℝ] E p := v.constr ℝ fun i => EuclideanSpace.single (Fin.castLE h i) (1 : ℝ)
  refine ⟨f.isometryOfOrthonormal (v := v) ?_ ?_⟩
  · simp [v]
  · have : f ∘ v = (EuclideanSpace.basisFun (Fin p) ℝ) ∘ Fin.castLE h := by
      funext i
      simp [f]
    rw [this]
    exact (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.comp _ (Fin.castLE_injective h)

lemma flat {n p : ℕ} (L : E n →ₗᵢ[ℝ] E p) (r : ℝ) (x : E p)
    (hx : x ∈ L '' Metric.ball 0 r) : HasMeanCurvatureAt n (L '' Metric.ball 0 r) x 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [mem_ball_zero_iff] at hy
  refine ⟨Metric.ball 0 (r - ‖y‖), Metric.ball (L y) (r - ‖y‖), L, fun _ => 0, Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
    contDiffOn_const, rfl, fderiv_const_apply _, by simp, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff] at hu
      refine ⟨⟨y + u, ?_, by simp⟩, ?_⟩
      · rw [mem_ball_zero_iff]; linarith [norm_add_le y u]
      · simpa [mem_ball_iff_norm] using hu
    · rintro ⟨⟨w, -, rfl⟩, hw⟩
      refine ⟨w - y, ?_, by simp⟩
      rw [mem_ball_iff_norm, ← map_sub, L.norm_map] at hw
      simpa using hw
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : iteratedFDeriv ℝ 2 (fun _ : E n => (0 : E p)) = 0 := iteratedFDeriv_fun_zero
    rw [this]; rfl

lemma small {n p : ℕ} (hn : 1 ≤ n) (h : n ≤ p) (c : ENNReal) (hc : 0 < c) :
    ∃ M : Set (E p), (0 : E p) ∈ M ∧ (∀ x ∈ M, HasMeanCurvatureAt n M x 0) ∧
        (Measure.euclideanHausdorffMeasure n : Measure (E p)) (M ∩ Metric.ball 0 1) < c := by
  obtain ⟨L⟩ := embed h
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : E n) 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => ENNReal.ofReal (r ^ n) :=
        ENNReal.continuous_ofReal.comp (continuous_pow n)
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [zero_pow (by omega : n ≠ 0)] using h2
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr measure_ball_lt_top.ne)
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually_lt_const hc).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  refine ⟨L '' Metric.ball 0 r, ⟨0, Metric.mem_ball_self hr0, map_zero L⟩, flat L r, ?_⟩
  refine (measure_mono Set.inter_subset_left).trans_lt ?_
  rw [L.isometry.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.addHaar_ball_of_pos _ _ hr0, finrank_euclideanSpace_fin]
  exact hr

variable {p : ℕ} {γ : ℝ → E p}

lemma lip (hC : ContDiff ℝ 2 γ) (h1 : ∀ t, ‖deriv γ t‖ = 1) (s t : ℝ) :
    ‖γ t - γ s‖ ≤ |t - s| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := γ) (C := 1) (x := s) (y := t)
    (fun x _ => hC.differentiable (by norm_num) x) (fun x _ => (h1 x).le) trivial trivial
  simpa using this

lemma open_curve (hC : ContDiff ℝ 2 γ) (h1 : ∀ t, ‖deriv γ t‖ = 1) (h0 : γ 0 = 0) :
    2 ≤ volume {t : ℝ | γ t ∈ Metric.ball (0 : E p) 1} := by
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ {t : ℝ | γ t ∈ Metric.ball (0 : E p) 1} := by
    intro t ht
    have := lip hC h1 0 t
    rw [h0, sub_zero, sub_zero] at this
    exact mem_ball_zero_iff.2 (this.trans_lt (abs_lt.2 ht))
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Real.volume_Ioo]; norm_num

/-- a closed unit speed curve has total curvature at least one -/
lemma closed_curv (hC : ContDiff ℝ 2 γ) (h1 : ∀ t, ‖deriv γ t‖ = 1) {T : ℝ} (hT : 0 < T)
    (hp : γ T = γ 0) : 1 ≤ ∫ t in Set.Ico 0 T, ‖deriv (deriv γ) t‖ := by
  by_contra hlt
  push Not at hlt
  have hC1 : ContDiff ℝ 1 (deriv γ) := ((contDiff_succ_iff_deriv (n := 1)).1 hC).2.2
  have hd1 : Differentiable ℝ (deriv γ) := hC1.differentiable (by norm_num)
  have hcont : Continuous (deriv (deriv γ)) := hC1.continuous_deriv le_rfl
  rw [integral_Ico_eq_integral_Ioc] at hlt
  have hdev : ∀ t ∈ Set.Icc 0 T, ‖deriv γ t - deriv γ 0‖ < 1 := by
    intro t ht
    rw [← intervalIntegral.integral_deriv_eq_sub (fun x _ => hd1 x)
      (hcont.intervalIntegrable 0 t)]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_lt (lt_of_le_of_lt ?_ hlt)
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set (hcont.norm.integrableOn_Ioc) (.of_forall fun x => norm_nonneg _)
      (Set.Ioc_subset_Ioc_right ht.2).eventuallyLE
  have hder : ∀ t, HasDerivAt (fun t => inner ℝ (γ t) (deriv γ 0))
      (inner ℝ (deriv γ t) (deriv γ 0)) t := by
    intro t
    simpa using (hC.differentiable (by norm_num) t).hasDerivAt.inner ℝ
      (hasDerivAt_const t (deriv γ 0))
  have hmono : StrictMonoOn (fun t => inner ℝ (γ t) (deriv γ 0)) (Set.Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hder t).deriv]
    have h2 := hdev t (interior_subset ht)
    have h3 := norm_sub_sq_real (deriv γ t) (deriv γ 0)
    rw [h1, h1] at h3
    nlinarith [norm_nonneg (deriv γ t - deriv γ 0)]
  have := hmono (Set.left_mem_Icc.2 hT.le) (Set.right_mem_Icc.2 hT.le) hT
  simp only [hp, lt_self_iff_false] at this

lemma closed_curve (hC : ContDiff ℝ 2 γ) (h1 : ∀ t, ‖deriv γ t‖ = 1) (h0 : γ 0 = 0) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic γ T)
    (hcurv : ∫ t in {t : ℝ | t ∈ Set.Ico 0 T ∧ γ t ∈ Metric.ball (0 : E p) 1},
      ‖deriv (deriv γ) t‖ < 1) :
    2 ≤ volume {t : ℝ | t ∈ Set.Ico 0 T ∧ γ t ∈ Metric.ball (0 : E p) 1} := by
  have hT0 : γ T = 0 := by have := hp 0; rwa [zero_add, h0] at this
  have hl : ∀ t, ‖γ t‖ ≤ |t| := fun t => by simpa [h0] using lip hC h1 0 t
  have hr : ∀ t, ‖γ t‖ ≤ |t - T| := fun t => by simpa [hT0] using lip hC h1 T t
  rcases le_or_gt 2 T with h2 | h2
  · have hsub : Set.Ico (0 : ℝ) 1 ∪ Set.Ioo (T - 1) T ⊆
        {t : ℝ | t ∈ Set.Ico 0 T ∧ γ t ∈ Metric.ball (0 : E p) 1} := by
      rintro t (ht | ht)
      · refine ⟨⟨ht.1, by linarith [ht.2]⟩, mem_ball_zero_iff.2 ((hl t).trans_lt ?_)⟩
        rw [abs_of_nonneg ht.1]; exact ht.2
      · refine ⟨⟨by linarith [ht.1], ht.2⟩, mem_ball_zero_iff.2 ((hr t).trans_lt ?_)⟩
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [measure_union _ measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo]
    · norm_num
    · rw [Set.disjoint_left]
      intro t ht ht'
      linarith [ht.2, ht'.1]
  · exfalso
    have hset : {t : ℝ | t ∈ Set.Ico 0 T ∧ γ t ∈ Metric.ball (0 : E p) 1} = Set.Ico 0 T := by
      ext t
      refine ⟨fun h => h.1, fun h => ⟨h, mem_ball_zero_iff.2 ?_⟩⟩
      rcases lt_or_ge t 1 with h3 | h3
      · exact (hl t).trans_lt (by rw [abs_of_nonneg h.1]; exact h3)
      · exact (hr t).trans_lt (by rw [abs_lt]; constructor <;> linarith [h.1, h.2])
    rw [hset] at hcurv
    exact absurd (closed_curv hC h1 hT (by rw [hT0, h0])) (not_le.2 hcurv)

end FlatDisc

theorem OMA.solution : type_of% @OMA.S_mo_343613_c2.main :=
  ⟨fun _ _ hn h c hc => FlatDisc.small hn h c hc, fun _ _ hC h1 h0 =>
    ⟨FlatDisc.open_curve hC h1 h0, fun _ hT hp hcurv =>
      FlatDisc.closed_curve hC h1 h0 hT hp hcurv⟩⟩
