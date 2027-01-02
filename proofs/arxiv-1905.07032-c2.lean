import OMAStatements.S_arxiv_1905_07032_c2
import Mathlib

/-!
Proof of arxiv-1905.07032-c2. Source of the argument: A. Iosevich, C.-K. Lai, B. Liu, E. Wyman, Fourier frames for
surface-carried measures, Theorem 1.7 and Section 5, https://arxiv.org/abs/1905.07032: averaging eigenfunctions of `M`
over the finite group `G` gives `G`-invariant eigenfunctions, whose restrictions to the tile `D` span `L²(D)`.

Steps written out here. (1) The volume of a compact `M` is finite, because the inverse charts are locally Lipschitz for
the Riemannian distance; hence `G` is finite. (2) A Riemannian isometry preserves the distance, hence the volume, and
transports gradients, hence it maps eigenfunctions to eigenfunctions. (3) Eigenfunctions with different eigenvalues are
orthogonal on `M`, and on `D` when they are `G`-invariant, since an integral over `M` is the sum over `G` of integrals
over `D`. (4) A function in `L²(D)` orthogonal to all averaged basis functions extends `G`-periodically to a function in
`L²(M)` orthogonal to the basis of `L²(M)`, so it vanishes. (5) Gram-Schmidt inside each eigenspace gives the basis.
-/

open OMA.S_arxiv_1905_07032_c2 MeasureTheory Manifold Bundle Set
open scoped ContDiff ENNReal NNReal Topology

namespace P1905c2

section geom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

section
variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]

theorem continuousMetric :
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) := by
  obtain ⟨g, hg, h⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
    (E := fun x : M => TangentSpace 𝓘(ℝ, E) x)
  exact ⟨⟨g, hg.continuous, h⟩⟩

noncomputable local instance instA (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) :=
  normedAddCommGroupTangentSpaceVectorSpace x

noncomputable local instance instB (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  normedSpaceTangentSpaceVectorSpace x

theorem ptw [IsManifold 𝓘(ℝ, E) 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (x : M) : ∃ C : ℝ≥0, ∀ᶠ y in 𝓝[range 𝓘(ℝ, E)] (extChartAt 𝓘(ℝ, E) x x),
    ∀ v : TangentSpace 𝓘(ℝ, E) y,
    ‖mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) y v‖ₑ ≤ C * ‖v‖ₑ := by
  rcases eventually_enorm_mfderivWithin_symm_extChartAt_lt 𝓘(ℝ, E) x with ⟨C, C_pos, hC⟩
  refine ⟨C, hC.mono fun y hy v => ?_⟩
  exact (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left hy.le _)

theorem chart_lipschitz (x : M) :
    ∃ C : ℝ≥0, ∃ r > 0, Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, E) x).symm (Metric.ball (extChartAt 𝓘(ℝ, E) x x) r) := by
  haveI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    continuousMetric
  haveI : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  rcases ptw (E := E) x with ⟨C, hC⟩
  obtain ⟨r, r_pos, hr⟩ : ∃ r > 0,
      Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ∩ range 𝓘(ℝ, E) ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩
        {y | ∀ v : TangentSpace 𝓘(ℝ, E) y,
          ‖mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) y v‖ₑ ≤ C * ‖v‖ₑ} :=
    Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) hC)
  have hr' : Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩
        {y | ∀ v : TangentSpace 𝓘(ℝ, E) y,
          ‖mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) y v‖ₑ ≤ C * ‖v‖ₑ} := by
    intro y hy
    exact hr ⟨hy, by simp⟩
  refine ⟨C, r, r_pos, fun y hy => (hr' hy).1, ?_⟩
  intro a ha b hb
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  let η := ContinuousAffineMap.lineMap (R := ℝ) a b
  set γ := (extChartAt 𝓘(ℝ, E) x).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ((extChartAt 𝓘(ℝ, E) x).target ∩
        {y | ∀ v : TangentSpace 𝓘(ℝ, E) y,
          ‖mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) y v‖ₑ ≤ C * ‖v‖ₑ}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
     ← segment_eq_image_lineMap, η]
    exact Subset.trans ((convex_ball _ _).segment_subset ha hb) hr'
  simp only [preimage_inter, subset_inter_iff] at hη
  have η_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have : riemannianEDist 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x).symm a) ((extChartAt 𝓘(ℝ, E) x).symm b)
      ≤ pathELength 𝓘(ℝ, E) γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp η_smooth hη.1
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply this.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1 =
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) (η t))
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t 1) := congr($this 1)
  rw [this]
  refine (hη.2 ht _).trans ?_
  gcongr
  simp only [mfderivWithin_eq_fderivWithin]
  exact le_of_eq rfl

theorem vol_finite [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    IsFiniteMeasure (vol E M) := by
  constructor
  apply isCompact_univ.measure_lt_top_of_nhdsWithin
  intro x _
  obtain ⟨C, r, hr, hsub, hL⟩ := chart_lipschitz (E := E) x
  rw [nhdsWithin_univ]
  refine ⟨(extChartAt 𝓘(ℝ, E) x).symm '' (Metric.ball (extChartAt 𝓘(ℝ, E) x x) r), ?_, ?_⟩
  · have h1 : (extChartAt 𝓘(ℝ, E) x).source ∩ (extChartAt 𝓘(ℝ, E) x) ⁻¹'
        (Metric.ball (extChartAt 𝓘(ℝ, E) x x) r) ∈ 𝓝 x :=
      Filter.inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    filter_upwards [h1] with y hy
    exact ⟨_, hy.2, (extChartAt 𝓘(ℝ, E) x).left_inv hy.1⟩
  · borelize E
    refine (hL.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (by positivity)).trans_lt ?_
    refine ENNReal.mul_lt_top (by simp) ?_
    exact measure_ball_lt_top

end

/-- an isometry does not increase the distance -/
theorem isom_edist_le [IsRiemannianManifold 𝓘(ℝ, E) M] (φ : Equiv.Perm M)
    (hφ : IsRiemannianIsometry E φ) (x y : M) : edist (φ x) (φ y) ≤ edist x y := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)), IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hr
  refine lt_of_le_of_lt ?_ hl
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ := hφ.1.of_le (by norm_num)
  refine (riemannianEDist_le_pathELength (γ := φ ∘ γ) (a := 0) (b := 1)
    (hs.comp_contMDiffOn hγ) (by simp [h0]) (by simp [h1]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0:ℝ) 1) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc zero_lt_one t ht
  have h := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (s := Icc (0:ℝ) 1) t (hs.mdifferentiableAt one_ne_zero (x := γ t))
    (hγ.mdifferentiableOn one_ne_zero t ht) hu
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ ∘ γ) (Icc 0 1) t 1 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (γ t)) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1) :=
    congr($h 1)
  rw [h2]
  have h3 := hφ.2.2 (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)
  simp only [enorm, nnnorm]
  apply le_of_eq
  congr 1
  exact Subtype.ext h3

/-- inverses of Riemannian isometries in a group are Riemannian isometries: distance version -/
noncomputable def toIso [IsRiemannianManifold 𝓘(ℝ, E) M] (φ : Equiv.Perm M)
    (hφ : IsRiemannianIsometry E φ) (hφ' : IsRiemannianIsometry E φ⁻¹) : M ≃ᵢ M where
  toEquiv := φ
  isometry_toFun := by
    intro x y
    apply le_antisymm (isom_edist_le φ hφ x y)
    have := isom_edist_le φ⁻¹ hφ' (φ x) (φ y)
    simpa using this

theorem isom_mp [IsRiemannianManifold 𝓘(ℝ, E) M] [MeasurableSpace M] [BorelSpace M] (φ : Equiv.Perm M)
    (hφ : IsRiemannianIsometry E φ) (hφ' : IsRiemannianIsometry E φ⁻¹) :
    MeasurePreserving φ (vol E M) (vol E M) ∧ MeasurableEmbedding φ :=
  ⟨(toIso φ hφ hφ').measurePreserving_hausdorffMeasure _,
   (toIso φ hφ hφ').toHomeomorph.measurableEmbedding⟩

theorem inner_grad (ψ : M → ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (grad E ψ x) v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x v := by
  unfold grad
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : CompleteSpace (TangentSpace 𝓘(ℝ, E) x) := FiniteDimensional.complete ℝ _
  exact InnerProductSpace.toDual_symm_apply

theorem isom_inner (φ : Equiv.Perm M) (hφ : IsRiemannianIsometry E φ) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w) = inner ℝ v w := by
  let L : TangentSpace 𝓘(ℝ, E) x →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) (φ x) :=
    ⟨(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x).toLinearMap, hφ.2.2 x⟩
  exact L.inner_map_map v w

theorem isom_surj (φ : Equiv.Perm M) (hφ : IsRiemannianIsometry E φ) (x : M) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (φ x)) := inferInstanceAs (FiniteDimensional ℝ E)
  let L : TangentSpace 𝓘(ℝ, E) x →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) (φ x) :=
    ⟨(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x).toLinearMap, hφ.2.2 x⟩
  have hr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (φ x)) := rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hr).1 L.injective

theorem grad_transport (φ : Equiv.Perm M) (hφ : IsRiemannianIsometry E φ) (ψ : M → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) (x : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (grad E ψ x) = grad E (ψ ∘ φ.symm) (φ x) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v, rfl⟩ := isom_surj φ hφ x w
  rw [isom_inner φ hφ, inner_grad, inner_grad]
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ψ ∘ φ.symm) := hψ.comp hφ.2.1
  have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) x
    (hc.mdifferentiableAt (by simp) (x := φ x)) (hφ.1.mdifferentiableAt (by simp))
  have e : (ψ ∘ φ.symm) ∘ φ = ψ := by ext y; simp
  rw [e] at h
  rw [h]
  rfl

end geom

end P1905c2

namespace P1905c2

section eig

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [EMetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem eig_comp [IsRiemannianManifold 𝓘(ℝ, E) M] {f : M → 𝕜} {a : ℝ} (hf : IsLaplaceEigenfunction E f a)
    (φ : Equiv.Perm M) (hφ : IsRiemannianIsometry E φ) (hφ' : IsRiemannianIsometry E φ⁻¹) :
    IsLaplaceEigenfunction E (f ∘ φ) a := by
  obtain ⟨hmp, hemb⟩ := isom_mp φ hφ hφ'
  have key : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ → ∀ x : M,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) (f ∘ φ) x (grad E ψ x) : 𝕜) =
        (fun y => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) f y (grad E (ψ ∘ φ.symm) y) : 𝕜)) (φ x) := by
    intro ψ hψ x
    have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, 𝕜)) x
      (hf.smooth.mdifferentiableAt (by simp) (x := φ x)) (hφ.1.mdifferentiableAt (by simp))
    rw [h]
    simp only [← grad_transport φ hφ ψ hψ x]
    rfl
  refine ⟨hf.smooth.comp hφ.1, ?_, ?_⟩
  · intro ψ hψ
    have h1 := hf.integrable (ψ ∘ φ.symm) (hψ.comp hφ.2.1)
    have h2 := (hmp.integrable_comp_emb hemb).2 h1
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    exact (key ψ hψ x).symm
  · intro ψ hψ
    have h1 := hf.green (ψ ∘ φ.symm) (hψ.comp hφ.2.1)
    rw [integral_congr_ae (Filter.Eventually.of_forall (key ψ hψ))]
    rw [hmp.integral_comp hemb (fun y => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) f y (grad E (ψ ∘ φ.symm) y) : 𝕜)), h1]
    congr 1
    rw [← hmp.integral_comp hemb]
    simp

theorem eig_add {f g : M → 𝕜} {a : ℝ} [IsFiniteMeasure (vol E M)] (hf : IsLaplaceEigenfunction E f a)
    (hg : IsLaplaceEigenfunction E g a) : IsLaplaceEigenfunction E (fun x => f x + g x) a := by
  have key : ∀ ψ : M → ℝ, ∀ x : M,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) (fun x => f x + g x) x (grad E ψ x) : 𝕜) =
        @HAdd.hAdd 𝕜 𝕜 𝕜 _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) f x (grad E ψ x))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) g x (grad E ψ x)) := by
    intro ψ x
    have h := mfderiv_add (I := 𝓘(ℝ, E)) (z := x) (hf.smooth.mdifferentiableAt (by simp) (x := x))
      (hg.smooth.mdifferentiableAt (by simp) (x := x))
    exact congr($h (grad E ψ x))
  refine ⟨hf.smooth.add hg.smooth, ?_, ?_⟩
  · intro ψ hψ
    exact ((hf.integrable ψ hψ).add (hg.integrable ψ hψ)).congr
      (Filter.Eventually.of_forall fun x => (key ψ x).symm)
  · intro ψ hψ
    have i1 : Integrable (fun x => ψ x • f x) (vol E M) :=
      (hψ.continuous.smul hf.smooth.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun x => ψ x • g x) (vol E M) :=
      (hψ.continuous.smul hg.smooth.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_congr_ae (Filter.Eventually.of_forall (key ψ)),
      integral_add (hf.integrable ψ hψ) (hg.integrable ψ hψ), hf.green ψ hψ, hg.green ψ hψ, ← smul_add,
      ← integral_add i1 i2]
    simp only [smul_add]

theorem eig_clm {𝕜' : Type*} [RCLike 𝕜'] {f : M → 𝕜} {a : ℝ} [IsFiniteMeasure (vol E M)]
    (hf : IsLaplaceEigenfunction E f a) (L : 𝕜 →L[ℝ] 𝕜') : IsLaplaceEigenfunction E (fun x => L (f x)) a := by
  have key : ∀ ψ : M → ℝ, ∀ x : M,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜') (fun x => L (f x)) x (grad E ψ x) : 𝕜') =
        L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) f x (grad E ψ x) : 𝕜) := by
    intro ψ x
    have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, 𝕜)) (I'' := 𝓘(ℝ, 𝕜')) (g := L) x
      (L.contMDiff.mdifferentiableAt (n := ∞) (by simp) (x := f x)) (hf.smooth.mdifferentiableAt (by simp))
    rw [L.mfderiv_eq] at h
    exact congr($h (grad E ψ x))
  refine ⟨L.contMDiff.comp hf.smooth, ?_, ?_⟩
  · intro ψ hψ
    exact (L.integrable_comp (hf.integrable ψ hψ)).congr
      (Filter.Eventually.of_forall fun x => (key ψ x).symm)
  · intro ψ hψ
    have i1 : Integrable (fun x => ψ x • f x) (vol E M) :=
      (hψ.continuous.smul hf.smooth.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_congr_ae (Filter.Eventually.of_forall (key ψ)),
      L.integral_comp_comm (hf.integrable ψ hψ), hf.green ψ hψ, map_smul, ← L.integral_comp_comm i1]
    simp only [map_smul]

theorem eig_zero (a : ℝ) : IsLaplaceEigenfunction E (fun _ : M => (0 : 𝕜)) a := by
  have key : ∀ ψ : M → ℝ, ∀ x : M,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) (fun _ : M => (0 : 𝕜)) x (grad E ψ x) : 𝕜) = 0 := by
    intro ψ x
    rw [mfderiv_const]; rfl
  refine ⟨contMDiff_const, ?_, ?_⟩
  · intro ψ hψ
    exact (integrable_zero M 𝕜 (vol E M)).congr (Filter.Eventually.of_forall fun x => (key ψ x).symm)
  · intro ψ hψ
    refine (integral_congr_ae (g := fun _ => (0 : 𝕜)) (Filter.Eventually.of_forall (key ψ))).trans ?_
    simp

theorem orth_real {u v : M → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hu : IsLaplaceEigenfunction E u a) (hv : IsLaplaceEigenfunction E v b) :
    ∫ x, v x * u x ∂(vol E M) = 0 := by
  have h1 := hu.green v hv.smooth
  have h2 := hv.green u hu.smooth
  have e : ∀ x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x (grad E v x) : ℝ) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) v x (grad E u x) : ℝ) := by
    intro x
    have h3 := inner_grad (E := E) u x (grad E v x)
    have h4 := inner_grad (E := E) v x (grad E u x)
    rw [real_inner_comm] at h4
    exact h3.symm.trans h4
  rw [integral_congr_ae (Filter.Eventually.of_forall e), h2] at h1
  have e2 : ∫ x, u x • v x ∂(vol E M) = ∫ x, v x • u x ∂(vol E M) := by
    congr 1; ext x; simp [mul_comm]
  rw [e2] at h1
  simp only [smul_eq_mul] at h1
  have : (b - a) * ∫ x, v x * u x ∂(vol E M) = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hab
  · exact h

theorem orth_half {w : M → ℝ} {v : M → 𝕜} {a b : ℝ} (hab : a ≠ b) [IsFiniteMeasure (vol E M)]
    (hw : IsLaplaceEigenfunction E w a) (hv : IsLaplaceEigenfunction E v b) :
    ∫ x, ((w x : ℝ) : 𝕜) * v x ∂(vol E M) = 0 := by
  have i1 : Integrable (fun x => ((w x : ℝ) : 𝕜) * v x) (vol E M) :=
      ((RCLike.continuous_ofReal.comp hw.smooth.continuous).mul hv.smooth.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  apply RCLike.ext
  · rw [← integral_re i1]
    have := orth_real hab.symm (eig_clm hv RCLike.reCLM) hw
    simpa using this
  · rw [← integral_im i1]
    have := orth_real hab.symm (eig_clm hv RCLike.imCLM) hw
    simpa using this

theorem orth {u v : M → 𝕜} {a b : ℝ} (hab : a ≠ b) [IsFiniteMeasure (vol E M)]
    (hu : IsLaplaceEigenfunction E u a) (hv : IsLaplaceEigenfunction E v b) :
    ∫ x, inner 𝕜 (u x) (v x) ∂(vol E M) = 0 := by
  have h1 := orth_half hab (eig_clm hu RCLike.reCLM) hv
  have h2 := orth_half hab (eig_clm hu RCLike.imCLM) hv
  have i1 : Integrable (fun x => ((RCLike.reCLM (u x) : ℝ) : 𝕜) * v x) (vol E M) :=
      ((RCLike.continuous_ofReal.comp (eig_clm hu RCLike.reCLM).smooth.continuous).mul
        hv.smooth.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun x => ((RCLike.imCLM (u x) : ℝ) : 𝕜) * v x) (vol E M) :=
      ((RCLike.continuous_ofReal.comp (eig_clm hu RCLike.imCLM).smooth.continuous).mul
        hv.smooth.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ x, inner 𝕜 (u x) (v x) = ((RCLike.reCLM (u x) : ℝ) : 𝕜) * v x -
      RCLike.I * (((RCLike.imCLM (u x) : ℝ) : 𝕜) * v x) := by
    intro x
    have : (starRingEnd 𝕜) (u x) = ((RCLike.re (u x) : ℝ) : 𝕜) - RCLike.I * ((RCLike.im (u x) : ℝ) : 𝕜) := by
      conv_lhs => rw [← RCLike.re_add_im (u x)]
      simp [mul_comm]
      ring
    simp only [RCLike.inner_apply, this, RCLike.reCLM_apply, RCLike.imCLM_apply]
    ring
  simp_rw [e]
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, h1, h2]
  simp

end eig

section hil

theorem assemble {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {ι : Type*} [Countable ι] (g : ι → K) (c : ι → ℝ) (P : ℝ → Submodule 𝕜 K) (hg : ∀ i, g i ∈ P (c i))
    (hP : ∀ a b, a ≠ b → ∀ u ∈ P a, ∀ v ∈ P b, inner 𝕜 u v = 0)
    (htot : ∀ h : K, (∀ i, inner 𝕜 (g i) h = 0) → h = 0) :
    ∃ (κ : Type) (b : HilbertBasis κ 𝕜 K), ∀ k, ∃ a, b k ∈ P a := by
  classical
  obtain ⟨en, hen⟩ := exists_injective_nat ι
  let f : ℝ → ℕ → K := fun a n => if h : ∃ i, en i = n ∧ c i = a then g h.choose else 0
  have hfP : ∀ a n, f a n ∈ P a := by
    intro a n
    by_cases h : ∃ i, en i = n ∧ c i = a
    · simp only [f, h, dif_pos]
      have := hg h.choose
      rwa [h.choose_spec.2] at this
    · simp only [f, h, dif_neg, not_false_iff]
      exact (P a).zero_mem
  have hfg : ∀ i, f (c i) (en i) = g i := by
    intro i
    have h : ∃ j, en j = en i ∧ c j = c i := ⟨i, rfl, rfl⟩
    simp only [f, h, dif_pos]
    rw [hen h.choose_spec.1]
  let e : ℝ → ℕ → K := fun a => InnerProductSpace.gramSchmidtNormed 𝕜 (f a)
  have hspan : ∀ a, Submodule.span 𝕜 (range (e a)) = Submodule.span 𝕜 (range (f a)) := fun a =>
    (InnerProductSpace.span_gramSchmidtNormed_range (f a)).trans (InnerProductSpace.span_gramSchmidt 𝕜 (f a))
  have heP : ∀ a n, e a n ∈ P a := by
    intro a n
    have h1 : e a n ∈ Submodule.span 𝕜 (range (e a)) := Submodule.subset_span ⟨n, rfl⟩
    rw [hspan a] at h1
    exact (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hfP a m)) h1
  let κ := Σ a : ℝ, {n : ℕ // e a n ≠ 0}
  let b : κ → K := fun k => e k.1 k.2
  have hb : Orthonormal 𝕜 b := by
    constructor
    · rintro ⟨a, n⟩
      exact (InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := 𝕜) (f a)).1 n
    · rintro ⟨a, n⟩ ⟨a', n'⟩ hne
      by_cases h : a = a'
      · subst h
        apply (InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := 𝕜) (f a)).2
        intro h'
        apply hne
        have h'' : n = n' := h'
        rw [h'']
      · exact hP a a' h _ (heP _ _) _ (heP _ _)
  refine ⟨κ, HilbertBasis.mkOfOrthogonalEqBot hb ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro h hh
    apply htot
    intro i
    have h0 : ∀ a n, inner 𝕜 (e a n) h = 0 := by
      intro a n
      by_cases hz : e a n = 0
      · rw [hz, inner_zero_left]
      · exact (Submodule.mem_orthogonal _ _).1 hh _ (Submodule.subset_span ⟨⟨a, n, hz⟩, rfl⟩)
    have h1 : g i ∈ Submodule.span 𝕜 (range (e (c i))) := by
      rw [hspan, ← hfg i]
      exact Submodule.subset_span ⟨_, rfl⟩
    generalize g i = y at h1
    induction h1 using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h0 _ n
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul t x _ hx => rw [inner_smul_left, hx, mul_zero]
  · intro k
    refine ⟨k.1, ?_⟩
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact heP _ _

end hil

end P1905c2

namespace P1905c2

theorem countable_of_orthonormal {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [TopologicalSpace.SeparableSpace K] {ι : Type*} {v : ι → K} (hv : Orthonormal 𝕜 v) : Countable ι := by
  apply Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2))
  · intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq 𝕜, hv.2 hij, hv.1 i, hv.1 j]
      simp; norm_num
    nlinarith [norm_nonneg (v i - v j)]
  · intro i; exact Metric.isOpen_ball
  · intro i; exact Metric.nonempty_ball.2 (by norm_num)

section fin

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [EMetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem tile_finite [IsFiniteMeasure (vol E M)] (G : Subgroup (Equiv.Perm M))
    (hG : ∀ φ ∈ G, MeasurePreserving φ (vol E M) (vol E M) ∧ MeasurableEmbedding φ)
    {D : Set M} (hD : MeasurableSet D) (hpos : 0 < vol E M D) (htile : Tiles E D G) : Finite G := by
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion₀ (ι := G) (vol E M) hpos
    (As := fun φ => (φ : Equiv.Perm M) '' D)
    (fun φ => ((hG φ φ.2).2.measurableSet_image.2 hD).nullMeasurableSet)
    (fun φ χ hne => htile.1 φ φ.2 χ χ.2 (fun h => hne (Subtype.ext h))) (measure_ne_top _ _)
  have h2 : {φ : G | vol E M D ≤ vol E M ((φ : Equiv.Perm M) '' D)} = univ := by
    ext φ
    simp only [mem_setOf_eq, mem_univ, iff_true]
    have := (hG φ φ.2).1.measure_preimage_emb (hG φ φ.2).2 ((φ : Equiv.Perm M) '' D)
    rw [preimage_image_eq _ (φ : Equiv.Perm M).injective] at this
    exact this.le
  rw [h2] at h
  exact Set.finite_univ_iff.1 h

theorem tile_int (G : Subgroup (Equiv.Perm M)) [Fintype G]
    (hG : ∀ φ ∈ G, MeasurePreserving φ (vol E M) (vol E M) ∧ MeasurableEmbedding φ)
    {D : Set M} (hD : MeasurableSet D) (htile : Tiles E D G) {F : M → 𝕜} (hF : Integrable F (vol E M)) :
    ∫ x, F x ∂(vol E M) = ∑ φ : G, ∫ x in D, F ((φ : Equiv.Perm M) x) ∂(vol E M) := by
  have h1 : (⋃ φ : G, (φ : Equiv.Perm M) '' D) =ᵐ[vol E M] (univ : Set M) := by
    rw [ae_eq_univ]
    convert htile.2 using 3
    ext x; simp
  rw [← setIntegral_univ, ← setIntegral_congr_set h1, integral_iUnion_ae (ι := G)
    (fun φ => ((hG φ φ.2).2.measurableSet_image.2 hD).nullMeasurableSet)
    (fun (φ : G) (χ : G) hne => htile.1 φ φ.2 χ χ.2 (fun h => hne (Subtype.ext h))) hF.integrableOn, tsum_fintype]
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact (hG φ φ.2).1.setIntegral_image_emb (hG φ φ.2).2 _ _

/-- a function orthogonal on `D` to all averages vanishes -/
theorem total [IsFiniteMeasure (vol E M)] (G : Subgroup (Equiv.Perm M)) [Fintype G]
    (hG : ∀ φ ∈ G, MeasurePreserving φ (vol E M) (vol E M) ∧ MeasurableEmbedding φ)
    {D : Set M} (hD : MeasurableSet D) (htile : Tiles E D G)
    {ι : Type*} (f : ι → M → 𝕜) (hf : ∀ i, MemLp (f i) 2 (vol E M))
    (hft : ∀ H : Lp 𝕜 2 (vol E M), (∀ i, ∫ x, inner 𝕜 (f i x) (H x) ∂(vol E M) = 0) → H = 0)
    (h : Lp 𝕜 2 ((vol E M).restrict D))
    (hh : ∀ i, ∫ x in D, inner 𝕜 (∑ φ : G, f i ((φ : Equiv.Perm M) x)) (h x) ∂(vol E M) = 0) : h = 0 := by
  classical
  let k : M → 𝕜 := D.indicator h
  have hk : MemLp k 2 (vol E M) := (memLp_indicator_iff_restrict hD).2 (Lp.memLp h)
  let H : M → 𝕜 := fun x => ∑ χ : G, k ((χ : Equiv.Perm M)⁻¹ x)
  have hH : MemLp H 2 (vol E M) := by
    apply memLp_finsetSum
    intro χ _
    exact hk.comp_measurePreserving (hG _ (G.inv_mem χ.2)).1
  have hHD : ∀ φ : G, ∀ᵐ x ∂((vol E M).restrict D), H ((φ : Equiv.Perm M) x) = h x := by
    intro φ
    have hnull : ∀ᵐ x ∂(vol E M), ∀ χ : G, χ ≠ φ →
        (φ : Equiv.Perm M) x ∉ (χ : Equiv.Perm M) '' D ∩ (φ : Equiv.Perm M) '' D := by
      rw [ae_all_iff]
      intro χ
      by_cases hc : χ = φ
      · simp [hc]
      · have h0 := htile.1 χ χ.2 φ φ.2 (fun h => hc (Subtype.ext h))
        have h1 := (hG φ φ.2).1.quasiMeasurePreserving.ae (compl_mem_ae_iff.2 h0)
        filter_upwards [h1] with x hx _
        exact hx
    rw [ae_restrict_iff' hD]
    filter_upwards [hnull] with x hx hxD
    have : H ((φ : Equiv.Perm M) x) = k ((φ : Equiv.Perm M)⁻¹ ((φ : Equiv.Perm M) x)) := by
      apply Finset.sum_eq_single φ
      · intro χ _ hne
        apply indicator_of_notMem
        intro hmem
        exact hx χ hne ⟨⟨_, hmem, by simp⟩, ⟨x, hxD, rfl⟩⟩
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [this]
    simp [k, hxD]
  have hz : hH.toLp H = 0 := by
    apply hft
    intro i
    have hint : Integrable (fun x => inner 𝕜 (f i x) (H x)) (vol E M) := by
      have := L2.integrable_inner (𝕜 := 𝕜) ((hf i).toLp (f i)) (hH.toLp H)
      refine this.congr ?_
      filter_upwards [(hf i).coeFn_toLp, hH.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    have e1 : ∫ x, inner 𝕜 (f i x) ((hH.toLp H) x) ∂(vol E M) = ∫ x, inner 𝕜 (f i x) (H x) ∂(vol E M) := by
      apply integral_congr_ae
      filter_upwards [hH.coeFn_toLp] with x h2
      rw [h2]
    rw [e1, tile_int G hG hD htile hint, ← hh i]
    have hm : ∀ φ : G, Integrable (fun x => inner 𝕜 (f i ((φ : Equiv.Perm M) x)) (h x)) ((vol E M).restrict D) := by
      intro φ
      have hfφ : MemLp (fun x => f i ((φ : Equiv.Perm M) x)) 2 ((vol E M).restrict D) :=
        ((hf i).comp_measurePreserving (hG φ φ.2).1).restrict D
      have := L2.integrable_inner (𝕜 := 𝕜) (hfφ.toLp _) h
      refine this.congr ?_
      filter_upwards [hfφ.coeFn_toLp] with x h1
      rw [h1]
    simp_rw [sum_inner]
    rw [integral_finsetSum _ (fun φ _ => hm φ)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    apply integral_congr_ae
    filter_upwards [hHD φ] with x hx
    rw [hx]
  have hz2 : H =ᵐ[vol E M] 0 := by
    have := hH.coeFn_toLp
    rw [hz] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  apply (Lp.eq_zero_iff_ae_eq_zero).2
  filter_upwards [hHD 1, ae_restrict_of_ae hz2] with x h1 h2
  rw [← h1]
  simpa using h2

end fin

theorem main_proof (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [EMetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    (spectral : HasEigenbasis E 𝕜 (univ : Set M))
    (G : Subgroup (Equiv.Perm M)) (hG : ∀ φ ∈ G, IsRiemannianIsometry E φ)
    (D : Set M) (hD : MeasurableSet D) (hpos : 0 < vol E M D) (htile : Tiles E D G) :
    HasEigenbasis E 𝕜 D := by
  haveI : IsFiniteMeasure (vol E M) := vol_finite
  haveI : SecondCountableTopology M := inferInstance
  have hG' : ∀ φ ∈ G, MeasurePreserving φ (vol E M) (vol E M) ∧ MeasurableEmbedding φ := fun φ h =>
    isom_mp φ (hG φ h) (hG _ (G.inv_mem h))
  haveI := tile_finite G hG' hD hpos htile
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨ι, b, hb⟩ := spectral
  choose f c hf hbf using hb
  haveI : Countable ι := by
    haveI : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by simp⟩
    haveI : SecondCountableTopology (Lp 𝕜 2 ((vol E M).restrict (univ : Set M))) :=
      Lp.SecondCountableTopology
    exact countable_of_orthonormal b.orthonormal
  have hcont : ∀ U : M → 𝕜, Continuous U → ∀ s : Set M, MemLp U 2 ((vol E M).restrict s) := fun U hU s =>
    (hU.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict s
  let P : ℝ → Submodule 𝕜 (Lp 𝕜 2 ((vol E M).restrict D)) := fun a =>
    { carrier := {u | ∃ U : M → 𝕜, IsLaplaceEigenfunction E U a ∧
        (∀ φ : G, ∀ x, U ((φ : Equiv.Perm M) x) = U x) ∧ u =ᵐ[(vol E M).restrict D] U}
      add_mem' := by
        rintro u v ⟨U, hU, hUG, huU⟩ ⟨V, hV, hVG, hvV⟩
        refine ⟨fun x => U x + V x, eig_add hU hV, fun φ x => by simp only [hUG, hVG], ?_⟩
        filter_upwards [Lp.coeFn_add u v, huU, hvV] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]
      zero_mem' := ⟨fun _ => 0, eig_zero a, fun _ _ => rfl, Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro t u ⟨U, hU, hUG, huU⟩
        refine ⟨fun x => t * U x, eig_clm hU (ContinuousLinearMap.mul ℝ 𝕜 t), fun φ x => by simp only [hUG], ?_⟩
        filter_upwards [Lp.coeFn_smul t u, huU] with x h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul] }
  have hsum : ∀ i, ∀ s : Finset G, IsLaplaceEigenfunction E (fun x => ∑ φ ∈ s, f i ((φ : Equiv.Perm M) x)) (c i) := by
    classical
    intro i s
    induction s using Finset.induction_on with
    | empty => simpa using eig_zero (c i)
    | insert φ s hφ ih =>
      simp only [Finset.sum_insert hφ]
      exact eig_add (eig_comp (hf i) φ (hG φ φ.2) (hG _ (G.inv_mem φ.2))) ih
  let U : ι → M → 𝕜 := fun i x => ∑ φ : G, f i ((φ : Equiv.Perm M) x)
  have hU : ∀ i, MemLp (U i) 2 ((vol E M).restrict D) := fun i => hcont _ (hsum i _).smooth.continuous D
  suffices hs : ∃ (κ : Type) (b : HilbertBasis κ 𝕜 (Lp 𝕜 2 ((vol E M).restrict D))), ∀ k, ∃ a, b k ∈ P a by
    obtain ⟨κ, B, hB⟩ := hs
    refine ⟨κ, B, fun k => ?_⟩
    obtain ⟨a, V, hV, _, h2⟩ := hB k
    exact ⟨V, a, hV, h2⟩
  refine assemble (fun i => (hU i).toLp (U i)) c P ?_ ?_ ?_
  · intro i
    refine ⟨U i, hsum i _, ?_, (hU i).coeFn_toLp⟩
    intro φ x
    exact Fintype.sum_equiv (Equiv.mulRight φ) _ _ (fun χ => by simp)
  · rintro a a' hne u ⟨V, hV, hVG, huV⟩ v ⟨W, hW, hWG, hvW⟩
    have h1 := orth hne hV hW
    have hint : Integrable (fun x => inner 𝕜 (V x) (W x)) (vol E M) :=
      (hV.smooth.continuous.inner hW.smooth.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [tile_int G hG' hD htile hint] at h1
    simp only [hVG, hWG, Finset.sum_const, Finset.card_univ] at h1
    rw [L2.inner_def]
    have h3 : ∫ x in D, inner 𝕜 (u x) (v x) ∂(vol E M) = ∫ x in D, inner 𝕜 (V x) (W x) ∂(vol E M) := by
      apply integral_congr_ae
      filter_upwards [huV, hvW] with x h4 h5
      rw [h4, h5]
    rw [h3]
    rcases smul_eq_zero.1 h1 with h | h
    · exact absurd h Fintype.card_ne_zero
    · exact h
  · intro h hh
    apply total G hG' hD htile f (fun i => by simpa using hcont _ (hf i).smooth.continuous univ) ?_ h ?_
    · intro H hH
      have h0 : ∀ H' : Lp 𝕜 2 ((vol E M).restrict univ),
          (∀ i, ∫ x, inner 𝕜 (f i x) (H' x) ∂((vol E M).restrict univ) = 0) → H' = 0 := by
        intro H' hH'
        have h1 : ∀ i, inner 𝕜 (b i) H' = 0 := by
          intro i
          rw [L2.inner_def, ← hH' i]
          apply integral_congr_ae
          filter_upwards [hbf i] with x hx
          rw [hx]
        have h2 : b.repr H' = 0 := by
          ext i
          rw [b.repr_apply_apply, h1 i]; rfl
        exact b.repr.map_eq_zero_iff.1 h2
      have hr : (vol E M).restrict univ = vol E M := Measure.restrict_univ
      rw [hr] at h0
      exact h0 H hH
    · intro i
      have h1 := hh i
      rw [L2.inner_def] at h1
      rw [← h1]
      apply integral_congr_ae
      filter_upwards [(hU i).coeFn_toLp] with x hx
      rw [hx]

end P1905c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07032_c2.main := by
  intro 𝕜 _ E _ _ _ M _ _ _ _ _ _ _ _ _ spectral G hG D hD hpos htile
  exact P1905c2.main_proof 𝕜 E M spectral G hG D hD hpos htile
