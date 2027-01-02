import OMAStatements.S_mo_279679_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_279679_c2
open scoped RealInnerProductSpace

private theorem ellipsoid_le {m n : ℕ} (A : Vec m →L[ℝ] Vec n)
    {u : Vec m} (hu : u ∈ Metric.closedBall (0 : Vec m) 1) (g : Vec n) :
    ⟪A u, g⟫ ≤ ‖ContinuousLinearMap.adjoint A g‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

theorem OMA.solution : type_of% @OMA.S_mo_279679_c2.main := by
  intro m k n A B c h P z
  have hc : IsCompact (region A B c) :=
    ((isCompact_closedBall _ _).image A.continuous).inter
      ((isCompact_closedBall _ _).image (B.continuous.add continuous_const))
  let s := fun g : Vec n => sSup ((fun x => ⟪x, g⟫) '' region A B c)
  have hs : Continuous s :=
    hc.continuous_sSup (f := fun g x => ⟪x, g⟫) (by
      exact continuous_snd.inner continuous_fst)
  have upper : ∀ g, s g ≤ bound A B c P z g := by
    intro g
    apply csSup_le (h.image _)
    rintro _ ⟨x, ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩, rfl⟩
    have ha (w : Vec n) : ⟪x, w⟫ ≤ ‖ContinuousLinearMap.adjoint A w‖ := by
      rw [← eu]
      exact ellipsoid_le A hu w
    have hb (w : Vec n) : ⟪x, w⟫ ≤ ‖ContinuousLinearMap.adjoint B w‖ + ⟪c, w⟫ := by
      rw [← ev, inner_add_left]
      exact add_le_add (ellipsoid_le B hv w) le_rfl
    refine le_min (ha g) (le_min (hb g) ?_)
    have ht := add_le_add (ha (g - (P g + z))) (hb (P g + z))
    rw [← inner_add_right, sub_add_cancel] at ht
    exact ht
  have hi : Integrable (fun g : Vec n => g) (stdGaussian (Vec n)) :=
    IsGaussian.integrable_id
  have hq : Integrable (fun g => P g + z) (stdGaussian (Vec n)) :=
    (P.integrable_comp hi).add (integrable_const _)
  have hb : Integrable (bound A B c P z) (stdGaussian (Vec n)) := by
    let D := ContinuousLinearMap.adjoint A
    let F := ContinuousLinearMap.adjoint B
    exact (D.integrable_comp hi).norm.inf
      (((F.integrable_comp hi).norm.add (hi.const_inner c)).inf
        ((D.integrable_comp (hi.sub hq)).norm.add
          ((F.integrable_comp hq).norm.add (hq.const_inner c))))
  obtain ⟨x, hx⟩ := h
  have lower (g : Vec n) : ⟪x, g⟫ ≤ s g := by
    have hcont : Continuous (fun y : Vec n => ⟪y, g⟫) := by fun_prop
    exact le_csSup (hc.image hcont).bddAbove (Set.mem_image_of_mem _ hx)
  exact integral_mono (integrable_of_le_of_le hs.aestronglyMeasurable
    (Filter.Eventually.of_forall lower) (Filter.Eventually.of_forall upper)
    (hi.const_inner x) hb) hb upper
