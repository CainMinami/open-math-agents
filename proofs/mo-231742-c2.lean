import OMAStatements.S_mo_231742_c2
open Filter Set MeasureTheory TopologicalSpace Metric OMA.S_mo_231742_c2
open scoped Topology Distributions Manifold ContDiff

variable {n : ℕ} {U : Opens (Space n)} {G : Set (Space n)}

private theorem makeCutoffs (hc : IsCompact G) (hu : G ⊆ U) :
    ∃ χ : ℕ → 𝓓(U, ℝ), OuterCutoffs G χ := by
  obtain ⟨δ, hd, hsub⟩ := hc.exists_cthickening_subset_open U.isOpen hu
  obtain ⟨r, -, hr, hlim⟩ := exists_seq_strictAnti_tendsto' hd
  have aux : ∀ k : ℕ, ∃ φ : 𝓓(U, ℝ), (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ G, φ x = 1) ∧ tsupport φ ⊆ cthickening (r k) G := by
    intro k
    have hin := (self_subset_thickening (hr k).1 G).trans
      (thickening_subset_interior_cthickening _ _)
    obtain ⟨f, hone, hz, hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      𝓘(ℝ, Space n) (n := ⊤) hc.isClosed hin
    have hs : tsupport f ⊆ cthickening (r k) G := by
      apply closure_minimal _ isClosed_cthickening
      exact fun x hx => by_contra fun h => hx (hz x h)
    exact ⟨⟨f, f.contMDiff.contDiff, hc.cthickening.of_isClosed_subset
      (isClosed_tsupport _) hs, hs.trans ((cthickening_mono (hr k).2.le G).trans hsub)⟩,
      hb, hone, hs⟩
  choose χ hb ho hs using aux
  refine ⟨χ, hb, ho, ?_⟩
  intro V hv hgv
  obtain ⟨ε, he, hv'⟩ := hc.exists_cthickening_subset_open hv hgv
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with k hk
  exact (hs k).trans ((cthickening_mono (le_of_lt hk) G).trans hv')

private theorem massLimit (hc : IsCompact G) (hu : G ⊆ U)
    {χ : ℕ → 𝓓(U, ℝ)} (hχ : OuterCutoffs G χ) (μ : Measure (Space n))
    (hμ : ∀ K : Set (Space n), IsCompact K → K ⊆ U → μ K < ⊤) :
    Tendsto (fun k => ∫ x, χ k x ∂μ) atTop (𝓝 (μ.real G)) := by
  obtain ⟨δ, hd, hsub⟩ := hc.exists_cthickening_subset_open U.isOpen hu
  let K := cthickening δ G
  have hK : IsCompact K := hc.cthickening
  rw [← integral_indicator_one (μ := μ) hc.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => (1 : ℝ)))
    (.of_forall fun k => (χ k).continuous.aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [hχ.2.2 _ isOpen_thickening (self_subset_thickening hd G)] with k hk
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (hχ.1 k x).1]
      exact (hχ.1 k x).2
    · have hz : χ k x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => hx (thickening_subset_cthickening δ G (hk h))
      simp [hz, hx]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (hμ K hK hsub).ne)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ G
    · filter_upwards with k
      rw [indicator_of_mem hx, (hχ.2.1 k).self_of_nhdsSet x hx]
      rfl
    · have hsub' : G ⊆ ({x} : Set (Space n))ᶜ := by simpa using hx
      filter_upwards [hχ.2.2 _ isClosed_singleton.isOpen_compl hsub'] with k hk
      rw [indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hk h rfl)).symm

theorem OMA.solution : type_of% @OMA.S_mo_231742_c2.main := by
  intro n U G hc hu F μ ν hfin hdiv
  refine ⟨makeCutoffs hc hu, ?_⟩
  intro χ hχ
  constructor
  · intro V hv hf
    have hsub : G ⊆ V ∪ interior G := by
      intro x hx
      by_cases hi : x ∈ interior G
      · exact Or.inr hi
      · exact Or.inl (hf ⟨subset_closure hx, hi⟩)
    filter_upwards [hχ.2.2 _ (hv.union isOpen_interior) hsub] with k hk
    unfold differential
    rw [TestFunction.fderivCLM_apply_of_le _ le_top]
    intro x hx
    have hg : x ∉ G := by
      intro h
      have he : ⇑(χ k) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
        (hχ.2.1 k).filter_mono (nhds_le_nhdsSet h)
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
      simpa only [fderiv_fun_const] using he.fderiv (𝕜 := ℝ)
    exact ⟨(hk (tsupport_fderiv_subset ℝ hx)).resolve_right
      (fun hi => hg (interior_subset hi)), hg⟩
  · simp_rw [hdiv]
    exact (massLimit hc hu hχ μ (fun K h s => (hfin K h s).1)).sub
      (massLimit hc hu hχ ν (fun K h s => (hfin K h s).2))
