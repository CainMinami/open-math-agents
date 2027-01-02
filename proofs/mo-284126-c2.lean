import OMAStatements.S_mo_284126_c2
open OMA.S_mo_284126_c2 Filter Topology Metric Complex
theorem OMA.solution : type_of% @OMA.S_mo_284126_c2.main := by
  constructor
  · intro E F _ _ _ _ _
    have iffCR (f : E → F) (x : E) : DifferentiableAt ℂ f x ↔ CR f x := by
      constructor
      · intro h
        refine ⟨h.restrictScalars ℝ, fun v => ?_⟩
        simp [h.fderiv_restrictScalars ℝ]
      rintro ⟨h, hi⟩
      apply (differentiableAt_iff_restrictScalars ℝ h).2
      let A := fderiv ℝ f x
      have lin (c : ℂ) (v : E) : A (c • v) = c • A v := by
        conv_lhs => rw [← re_add_im c]
        conv_rhs => rw [← re_add_im c]
        simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, A, hi]
      exact ⟨{ toFun := A, map_add' := A.map_add, map_smul' := lin,
               cont := A.continuous }, rfl⟩
    refine ⟨iffCR, ?_, ?_⟩
    · intro ξ hn a h
      by_contra ha
      apply hn
      ext v
      have hv : ((ξ (I • v) : ℂ) - I * (ξ v : ℂ)) • a = 0 := by
        rw [sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, h, sub_self]
      have e := (smul_eq_zero.mp hv).resolve_right ha
      simpa using congrArg Complex.im e
    intro U ho f hf
    have lines (k : E → F) (hk : ∀ x ∈ U, CR k x) (p v : E) :
        AnalyticOnNhd ℂ (fun z : ℂ => k (p + z • v)) {z : ℂ | p + z • v ∈ U} := by
      apply DifferentiableOn.analyticOnNhd
      · intro z hz
        exact (((iffCR k _).2 (hk _ hz)).comp z
          (show DifferentiableAt ℂ (fun t : ℂ => p + t • v) z by fun_prop)).differentiableWithinAt
      exact ho.preimage (show Continuous (fun t : ℂ => p + t • v) by fun_prop)
    refine ⟨lines f hf, ?_⟩
    intro hc g hg p hp he
    let S := {x : E | f =ᶠ[𝓝 x] g}
    have hs : IsOpen S := isOpen_setOfPred_eventually_nhds
    suffices U ⊆ S from fun x hx => (show f =ᶠ[𝓝 x] g from this hx).eq_of_nhds
    apply hc.subset_of_closure_inter_subset hs ⟨p, hp, he⟩
    rintro x ⟨hx, hu⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho x hu
    obtain ⟨y, hy, dy⟩ := Metric.mem_closure_iff.mp hx (r/8) (by positivity)
    change ∀ᶠ w in 𝓝 x, f w = g w
    filter_upwards [ball_mem_nhds x (show 0 < r/8 by positivity)] with w hw
    rw [mem_ball] at hw
    let L := fun z : ℂ => y + z • (w - y)
    have sub : ball (0 : ℂ) 2 ⊆ {z : ℂ | L z ∈ U} := by
      intro z hz
      apply hb
      rw [mem_ball]
      have dz : ‖z‖ < 2 := by simpa [mem_ball] using hz
      apply lt_of_le_of_lt (dist_triangle (L z) y x)
      rw [show dist (L z) y = ‖z‖ * dist w y by
        simp [L, dist_eq_norm, norm_smul], dist_comm y x]
      nlinarith [dist_triangle w x y, dist_nonneg (x := w) (y := y)]
    have ev : (fun z => f (L z)) =ᶠ[𝓝 0] (fun z => g (L z)) := by
      have ht : Tendsto L (𝓝 0) (𝓝 y) := by
        simpa [L] using (show Continuous L by unfold L; fun_prop).tendsto 0
      exact (show f =ᶠ[𝓝 y] g from hy).comp_tendsto ht
    have eq := ((lines f hf y (w-y)).mono sub).eqOn_of_preconnected_of_eventuallyEq
      ((lines g hg y (w-y)).mono sub) (convex_ball (0 : ℂ) 2).isPreconnected
      (mem_ball_self (by norm_num)) ev (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp)
    simpa using eq
  · let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
    refine ⟨fun z => (b z : ℂ), fun _ => 1, ofRealCLM.contDiff.comp b.contDiff,
      contDiff_const, ?_, ?_⟩
    · filter_upwards [b.eventuallyEq_one] with z hz
      change b z = 1 at hz
      simp [hz]
    intro h
    have e := congrFun h 2
    have hb : b 2 = 0 := b.zero_of_le_dist (by norm_num [b, dist_eq_norm])
    simp [hb] at e
