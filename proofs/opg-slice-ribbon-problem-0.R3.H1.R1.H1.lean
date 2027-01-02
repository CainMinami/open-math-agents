import OMAReductions.R_opg_slice_ribbon_problem_0_R3_H1_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Relative Morse perturbation by translation

We use the normal endpoint map with two extra coordinates. At a point of the
disk, resolve a displacement into its tangent and normal parts. Keep the
tangent coefficients as a second output alongside the normal endpoint.
This gives a single map between spaces of the same dimension, without a
choice of normal frames. A null direction of the distance Hessian lifts to
a null direction of this map, so Sard gives arbitrarily small good centers.

The cutoff is fixed around the original critical set. Compactness keeps the
transition region regular and makes the perturbation small in the C¹ norm.
-/

namespace OMA

open OMA.S_opg_slice_ribbon_problem_0 Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

private abbrev Plane := Euclidean 2
private abbrev Space4 := Euclidean 4
private abbrev Covector := Plane →L[ℝ] ℝ
private abbrev Params := Plane × Space4

/- The transpose of a tangent map, with values in the dual plane. -/
private noncomputable def transposeT :
    (Plane →L[ℝ] Space4) →L[ℝ] Space4 →L[ℝ] Covector :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => ((innerSL ℝ).comp L).flip
      map_add' := by
        intro L M
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        exact inner_add_left (L v) (M v) u
      map_smul' := by
        intro c L
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        change ⟪c • L v, u⟫ = c * ⟪L v, u⟫
        rw [real_inner_smul_left] }

private noncomputable def normalEq (f : Plane → Space4) (a : Space4) (x : Plane) :
    Covector :=
  transposeT (fderiv ℝ f x) (f x - a)

private lemma translated_derivative {f : Plane → Space4} (hf : ContDiff ℝ ∞ f)
    (a : Space4) :
    fderiv ℝ (radialHeight (fun y => f y - a)) =
      fun y => (2 : ℝ) • normalEq f a y := by
  funext x
  let g := fun y => f y - a
  have hg : HasFDerivAt g (fderiv ℝ f x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.sub_const a
  let I : Space4 →L[ℝ] Space4 →L[ℝ] ℝ := innerSL ℝ
  have hi := (I.hasFDerivAt.comp x hg).clm_apply hg
  have he : radialHeight g = fun y => (I ∘ g) y (g y) := by
    funext y
    exact (real_inner_self_eq_norm_sq (g y)).symm
  change fderiv ℝ (radialHeight g) x = _
  rw [he, hi.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  let u := fderiv ℝ f x v
  change ⟪g x, u⟫ + ⟪u, g x⟫ = (2 : ℝ) * ⟪u, g x⟫
  have hc : ⟪g x, u⟫ = ⟪u, g x⟫ := by rw [real_inner_comm]
  rw [hc, two_mul]

private noncomputable def gramT (f : Plane → Space4) (x : Plane) :
    Plane →L[ℝ] Covector :=
  (transposeT (fderiv ℝ f x)).comp (fderiv ℝ f x)

private lemma gram_equiv {f : Plane → Space4} {x : Plane}
    (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ e : Plane ≃L[ℝ] Covector, (e : Plane →L[ℝ] Covector) = gramT f x := by
  let L := (gramT f x).toLinearMap
  have hj : Function.Injective L := by
    intro v w h
    have hz : L (v - w) = 0 := by rw [map_sub, h, sub_self]
    have hq : ⟪fderiv ℝ f x (v - w), fderiv ℝ f x (v - w)⟫ = 0 :=
      DFunLike.congr_fun hz (v - w)
    apply sub_eq_zero.mp
    apply hi
    rw [map_zero]
    exact inner_self_eq_zero.mp hq
  let J : Plane ≃L[ℝ] Covector := (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) J.toLinearEquiv.finrank_eq).mp hj
  exact ⟨(LinearEquiv.ofBijective L ⟨hj, hs⟩).toContinuousLinearEquiv, rfl⟩

private noncomputable def resolveT (f : Plane → Space4) (x : Plane) :
    Covector →L[ℝ] Plane :=
  ContinuousLinearMap.inverse (gramT f x)

private lemma gram_smooth {f : Plane → Space4} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gramT f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (transposeT.contDiff.comp hd).clm_comp hd

private lemma resolve_smooth {f : Plane → Space4} (hf : ContDiff ℝ ∞ f)
    {x : Plane} (hi : Function.Injective (fderiv ℝ f x)) :
    ContDiffAt ℝ ∞ (resolveT f) x := by
  obtain ⟨e, he⟩ := gram_equiv hi
  have h : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : (Plane →L[ℝ] Covector) → Covector →L[ℝ] Plane)
      (gramT f x) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  exact h.comp x (gram_smooth hf).contDiffAt

private lemma resolve_gram {f : Plane → Space4} (hf : IsSliceDisk f)
    {x : Plane} (hx : x ∈ UnitDisk) (v : Plane) :
    resolveT f x (gramT f x v) = v := by
  obtain ⟨e, he⟩ := gram_equiv (hf.2.2 x hx).1
  unfold resolveT
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

private noncomputable def endpoint (f : Plane → Space4) (p : Params) : Params :=
  let b := resolveT f p.1 (normalEq f p.2 p.1)
  (b, p.2 + fderiv ℝ f p.1 b)

private lemma normal_joint_smooth {f : Plane → Space4} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : Params => normalEq f q.2 q.1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have ht : ContDiff ℝ ∞ (fun q : Params => fderiv ℝ f q.1) := hd.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun q : Params => f q.1 - q.2) :=
    (hf.comp contDiff_fst).sub contDiff_snd
  unfold normalEq
  exact (transposeT.contDiff.comp ht).clm_apply hu

private lemma normal_differentiable {f : Plane → Space4} (hf : ContDiff ℝ ∞ f)
    (a : Space4) (x : Plane) : DifferentiableAt ℝ (normalEq f a) x := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hu : ContDiff ℝ ∞ (fun y : Plane => f y - a) := hf.sub contDiff_const
  exact ((transposeT.contDiff.comp hd).clm_apply hu).differentiable (by simp) x

private lemma endpoint_smooth {f : Plane → Space4} (hf : IsSliceDisk f)
    (p : Params) (hp : p.1 ∈ UnitDisk) : ContDiffAt ℝ ∞ (endpoint f) p := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  have ht : ContDiff ℝ ∞ (fun q : Params => fderiv ℝ f q.1) := hd.comp contDiff_fst
  have hn := normal_joint_smooth hf.1
  have hr : ContDiffAt ℝ ∞ (fun q : Params => resolveT f q.1) p :=
    (resolve_smooth hf.1 (hf.2.2 p.1 hp).1).comp p contDiff_fst.contDiffAt
  let B := fun q : Params => resolveT f q.1 (normalEq f q.2 q.1)
  have hb : ContDiffAt ℝ ∞ B p := hr.clm_apply hn.contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun q : Params => fderiv ℝ f q.1 (B q)) p :=
    ht.contDiffAt.clm_apply hb
  have hs : ContDiffAt ℝ ∞ (fun q : Params => q.2 + fderiv ℝ f q.1 (B q)) p :=
    contDiff_snd.contDiffAt.add hv
  exact hb.prodMk hs

/- At a zero of u the derivative of the multiplier makes no contribution. -/
private lemma flat_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Plane → E →L[ℝ] F} {u : Plane → E} {x v : Plane}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x)
    (hz : u x = 0) (hv : fderiv ℝ u x v = 0) :
    fderiv ℝ (fun y => A y (u y)) x v = 0 := by
  rw [(hA.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv]
  simp [hz, hv]

private lemma lift_identity {f : Plane → Space4} (hf : IsSliceDisk f)
    {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) 1) (a : Space4) (b : Plane) :
    let T := fderiv ℝ f
    let z := fun y => resolveT f y (normalEq f a y)
    endpoint f ∘ (fun y => (y, a - T y b)) =ᶠ[𝓝 x]
      fun y => (z y + b, a + T y (z y)) := by
  intro T z
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  have hq : normalEq f (a - T y b) y = normalEq f a y + gramT f y b := by
    unfold normalEq
    rw [show f y - (a - T y b) = f y - a + T y b by abel, map_add]
    rfl
  change (resolveT f y (normalEq f (a - T y b) y),
    a - T y b + T y (resolveT f y (normalEq f (a - T y b) y))) = _
  rw [hq, map_add, resolve_gram hf (Metric.ball_subset_closedBall hy)]
  change (z y + b, a - T y b + T y (z y + b)) = _
  rw [map_add, add_comm (T y (z y)), ← add_assoc, sub_add_cancel]

/- Restrict an injective differential to the graph of u. Projection onto
the first factor recovers each original direction. -/
private lemma graph_kernel {F : Params → Params} {u : Plane → Space4}
    {x v : Plane} (hu : DifferentiableAt ℝ u x)
    (hd : DifferentiableAt ℝ F (x, u x))
    (hi : Function.Injective (fderiv ℝ F (x, u x)))
    (hv : fderiv ℝ (F ∘ (fun y => (y, u y))) x v = 0) : v = 0 := by
  let p : Plane → Params := fun y => (y, u y)
  have hp' := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hu.hasFDerivAt
  have hp : DifferentiableAt ℝ p x := hp'.differentiableAt
  have he : fderiv ℝ (F ∘ p) x = (fderiv ℝ F (p x)).comp (fderiv ℝ p x) :=
    fderiv_comp x hd hp
  have hk : fderiv ℝ p x v = 0 := by
    apply hi
    rw [map_zero]
    exact (DFunLike.congr_fun he v).symm.trans hv
  have hp1 : (fderiv ℝ p x v).1 = v :=
    congrArg (fun q : Params => q.1) (DFunLike.congr_fun hp'.fderiv v)
  rw [hk] at hp1
  exact hp1.symm

private lemma flat_pair {z : Plane → Plane} {w : Plane → Space4}
    {x v : Plane} (hz : DifferentiableAt ℝ z x) (hw : DifferentiableAt ℝ w x)
    (hzv : fderiv ℝ z x v = 0) (hwv : fderiv ℝ w x v = 0)
    (b : Plane) (a : Space4) :
    fderiv ℝ (fun y => (z y + b, a + w y)) x v = 0 := by
  have hpair := (hz.hasFDerivAt.add_const b).prodMk (hw.hasFDerivAt.const_add a)
  rw [hpair.fderiv]
  exact Prod.ext hzv hwv

private lemma lift_kernel {f : Plane → Space4} (hf : IsSliceDisk f)
    {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) 1) (a : Space4) (b : Plane)
    (hz : normalEq f a x = 0) (v : Plane)
    (hv : fderiv ℝ (normalEq f a) x v = 0)
    (hi : ∀ p : Params, p.1 ∈ UnitDisk → endpoint f p = (b, a) →
      Function.Injective (fderiv ℝ (endpoint f) p)) : v = 0 := by
  let T := fderiv ℝ f
  let u : Plane → Space4 := fun y => a - T y b
  let z : Plane → Plane := fun y => resolveT f y (normalEq f a y)
  let w : Plane → Space4 := fun y => T y (z y)
  have hx' : x ∈ UnitDisk := Metric.ball_subset_closedBall hx
  have hT : ContDiff ℝ ∞ T := hf.1.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ T x := hT.differentiable (by simp) x
  have hb : DifferentiableAt ℝ (fun _ : Plane => b) x := by fun_prop
  have hu : DifferentiableAt ℝ u x :=
    ((hd.clm_apply hb).hasFDerivAt.const_sub a).differentiableAt
  have hn := normal_differentiable hf.1 a x
  have hr := (resolve_smooth hf.1 (hf.2.2 x hx').1).differentiableAt (by simp)
  have hzd : DifferentiableAt ℝ z x := hr.clm_apply hn
  have hz0 : z x = 0 := by simp [z, hz]
  have hzv : fderiv ℝ z x v = 0 := flat_apply hr hn hz hv
  have hw : DifferentiableAt ℝ w x := hd.clm_apply hzd
  have hwv : fderiv ℝ w x v = 0 := flat_apply hd hzd hz0 hzv
  have he : endpoint f ∘ (fun y => (y, u y)) =ᶠ[𝓝 x] fun y => (z y + b, a + w y) :=
    lift_identity hf hx a b
  have he0 : endpoint f (x, u x) = (b, a) := by
    calc
      _ = (z x + b, a + T x (z x)) := he.eq_of_nhds
      _ = (b, a) := by rw [hz0, zero_add, map_zero, add_zero]
  have hE := (endpoint_smooth hf (x, u x) hx').differentiableAt (by simp)
  refine graph_kernel (F := endpoint f) (v := v) hu hE (hi (x, u x) hx' he0) ?_
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact flat_pair hzd hw hzv hwv b a

private lemma twice_injective {N : Plane → Covector} {x : Plane}
    (hd : DifferentiableAt ℝ N x)
    (hk : ∀ v, fderiv ℝ N x v = 0 → v = 0) :
    Function.Injective (fderiv ℝ (fun y => (2 : ℝ) • N y) x) := by
  change Function.Injective (fderiv ℝ ((2 : ℝ) • N) x)
  rw [(hd.hasFDerivAt.const_smul (2 : ℝ)).fderiv]
  intro v w hvw
  have h : (2 : ℝ) • fderiv ℝ N x (v - w) = 0 := by
    change ((2 : ℝ) • fderiv ℝ N x) (v - w) = 0
    rw [map_sub, hvw, sub_self]
  exact sub_eq_zero.mp (hk (v - w) ((smul_eq_zero.mp h).resolve_left (by norm_num)))

private lemma regular_center {f : Plane → Space4} (hf : IsSliceDisk f)
    (a : Space4) (b : Plane)
    (hi : ∀ p : Params, p.1 ∈ UnitDisk → endpoint f p = (b, a) →
      Function.Injective (fderiv ℝ (endpoint f) p))
    (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) 1)
    (hc : fderiv ℝ (radialHeight (fun y => f y - a)) x = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight (fun y => f y - a))) x) := by
  rw [translated_derivative hf.1 a] at hc ⊢
  have hz : normalEq f a x = 0 := (smul_eq_zero.mp hc).resolve_left (by norm_num)
  apply twice_injective (normal_differentiable hf.1 a x)
  intro v hv
  exact lift_kernel hf hx a b hz v hv hi

private lemma singular_image_null {F : Params → Params}
    (hsmooth : ∀ p : Params, p.1 ∈ UnitDisk → ContDiffAt ℝ ∞ F p)
    (μ : Measure Params) [μ.IsAddHaarMeasure] :
    μ (F '' {p : Params | p.1 ∈ UnitDisk ∧ (fderiv ℝ F p).det = 0}) = 0 := by
  let D := fderiv ℝ F
  let S := {p : Params | p.1 ∈ UnitDisk ∧ (D p).det = 0}
  have hd : ∀ p ∈ S, HasFDerivWithinAt F (D p) S p := by
    intro p hp
    exact ((hsmooth p hp.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hs : MeasurableSet S := by
    apply IsClosed.measurableSet
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    by_cases hx : p.1 ∈ UnitDisk
    · have hne : (D p).det ≠ 0 := fun h => hp ⟨hx, h⟩
      have hd' : ContDiffAt ℝ ∞ D p := (hsmooth p hx).fderiv_right (by simp)
      have hc : ContinuousAt (fun q => (D q).det) p :=
        ContinuousLinearMap.continuous_det.continuousAt.comp hd'.continuousAt
      filter_upwards [hc.eventually_ne hne] with q hq
      exact fun h => hq h.2
    · have hc : IsClosed {q : Params | q.1 ∈ UnitDisk} :=
        Metric.isClosed_closedBall.preimage continuous_fst
      filter_upwards [hc.isOpen_compl.mem_nhds hx] with q hq
      exact fun h => hq h.1
  have hle := addHaar_image_le_lintegral_abs_det_fderiv μ hs hd
  have he : (∫⁻ p in S, ENNReal.ofReal |(D p).det| ∂μ) = 0 := by
    calc
      _ = ∫⁻ _p in S, 0 ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hs] with p hp
        have hz : (D p).det = 0 := hp.2
        simp [hz]
      _ = 0 := by simp
  exact le_antisymm (hle.trans_eq he) bot_le

/- Equal-dimensional Sard, applied before projecting away the tangent coordinates. -/
private lemma good_center {f : Plane → Space4} (hf : IsSliceDisk f)
    {U : Set Space4} (ho : IsOpen U) (hu : (0 : Space4) ∈ U) :
    ∃ a ∈ U, ∀ x ∈ Metric.ball (0 : Plane) 1,
      fderiv ℝ (radialHeight (fun y => f y - a)) x = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight (fun y => f y - a))) x) := by
  let F := endpoint f
  let D := fderiv ℝ F
  let S := {p : Params | p.1 ∈ UnitDisk ∧ (D p).det = 0}
  let μ : Measure Params := Measure.addHaar
  have hnull : μ (F '' S) = 0 := singular_image_null (endpoint_smooth hf) μ
  have hpos : 0 < μ (Prod.snd ⁻¹' U : Set Params) :=
    (ho.preimage continuous_snd).measure_pos μ ⟨(0, 0), hu⟩
  obtain ⟨⟨b, a⟩, ha, hgood⟩ : ∃ q : Params, q ∈ Prod.snd ⁻¹' U ∧ q ∉ F '' S := by
    by_contra! h
    exact hpos.ne' (measure_mono_null (fun q hq => h q hq) hnull)
  refine ⟨a, ha, regular_center hf a b ?_⟩
  intro p hp he
  by_contra hn
  apply hgood
  refine ⟨p, ⟨hp, ?_⟩, he⟩
  change LinearMap.det (D p).toLinearMap = 0
  by_contra hne
  have hdet : IsUnit (LinearMap.det (D p).toLinearMap) := isUnit_iff_ne_zero.mpr hne
  exact hn fun x y h => (LinearMap.equivOfIsUnitDet hdet).injective (by
    dsimp only [LinearMap.equivOfIsUnitDet]
    rw [dif_pos (inferInstance : Nontrivial ℝ)]
    exact h)

private lemma choose_cutoff {f : Plane → Space4} (hf : IsSliceDisk f) :
    ∃ χ : ContDiffBump (0 : Plane), χ.rOut < 1 ∧
      ∀ x ∈ UnitDisk, fderiv ℝ (radialHeight f) x = 0 → x ∈ Metric.ball 0 χ.rIn := by
  let C := UnitDisk ∩ (fderiv ℝ (radialHeight f)) ⁻¹' {0}
  have hd : ContDiff ℝ ∞ (fderiv ℝ (radialHeight f)) :=
    (hf.1.norm_sq ℝ).fderiv_right (by simp)
  have hc : IsCompact C := (isCompact_closedBall (0 : Plane) 1).inter_right
    (isClosed_singleton.preimage hd.continuous)
  obtain ⟨z, hz, hmax⟩ := (hc.insert 0).exists_isMaxOn (Set.insert_nonempty _ _)
    (show ContinuousOn (fun y : Plane => dist y 0) (insert 0 C) from
      (continuous_id.dist continuous_const).continuousOn)
  have hlt : dist z 0 < 1 := by
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · simp
    exact lt_of_le_of_ne (Metric.mem_closedBall.mp hz.1) fun he =>
      (hf.2.2 z hz.1).2.2.2 (Metric.mem_sphere.mpr he) hz.2
  obtain ⟨r, hr, hr'⟩ := exists_between hlt
  obtain ⟨s, hs, hs'⟩ := exists_between hr'
  refine ⟨⟨r, s, dist_nonneg.trans_lt hr, hs⟩, hs', ?_⟩
  intro x hx he
  have hx' : x ∈ insert 0 C := Set.mem_insert_iff.mpr (Or.inr ⟨hx, he⟩)
  exact Metric.mem_ball.mpr ((hmax hx').trans_lt hr)

private noncomputable def shiftDisk (χ : Plane → ℝ) (a : Space4) (x : Plane) : Space4 :=
  -(χ x • a)

private lemma partial_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space4 → Plane → E} (hf : ContDiff ℝ ∞ (fun p : Params => F p.2 p.1)) :
    Continuous (fun p : Params => fderiv ℝ (F p.2) p.1) := by
  let G := fun p : Params => F p.2 p.1
  let L := ContinuousLinearMap.inl ℝ Plane Space4
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hf.fderiv_right (by simp)
  have he : (fun p : Params => fderiv ℝ (F p.2) p.1) =
      fun p : Params => (fderiv ℝ G p).comp L := by
    funext p
    have hi : HasFDerivAt (fun y : Plane => (y, p.2)) L p.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (c := p.2) (x := p.1))
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp p.1 hi).fderiv
  rw [he]
  exact (hd.clm_comp contDiff_const).continuous

private lemma shift_smooth (χ : ContDiffBump (0 : Plane)) :
    ContDiff ℝ ∞ (fun p : Params => shiftDisk χ p.2 p.1) := by
  have hc : ContDiff ℝ ∞ (fun p : Params => χ p.1) := χ.contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ (fun p : Params => p.2) := contDiff_snd
  unfold shiftDisk
  exact (hc.smul ha).neg

private lemma shifted_height_smooth {f : Plane → Space4} (hf : ContDiff ℝ ∞ f)
    (χ : ContDiffBump (0 : Plane)) :
    ContDiff ℝ ∞ (fun p : Params => radialHeight (f + shiftDisk χ p.2) p.1) := by
  have hg : ContDiff ℝ ∞ (fun p : Params => f p.1) := hf.comp contDiff_fst
  have hh : ContDiff ℝ ∞ (fun p : Params => f p.1 + shiftDisk χ p.2 p.1) :=
    hg.add (shift_smooth χ)
  unfold radialHeight
  exact hh.norm_sq ℝ

private def shift_region (H : Space4 → Plane → Space4) (R : Space4 → Plane → ℝ)
    (r ε : ℝ) : Set Params :=
  {p | (‖H p.2 p.1‖ < ε ∧ ‖fderiv ℝ (H p.2) p.1‖ < ε) ∧
    (p.1 ∈ Metric.ball 0 r ∨ fderiv ℝ (R p.2) p.1 ≠ 0)}

private lemma shift_region_open {H : Space4 → Plane → Space4} {R : Space4 → Plane → ℝ}
    (hH : ContDiff ℝ ∞ (fun p : Params => H p.2 p.1))
    (hR : ContDiff ℝ ∞ (fun p : Params => R p.2 p.1)) (r ε : ℝ) :
    IsOpen (shift_region H R r ε) := by
  have hd : Continuous (fun p : Params => fderiv ℝ (H p.2) p.1) :=
    partial_continuous (F := H) hH
  have hg : Continuous (fun p : Params => fderiv ℝ (R p.2) p.1) :=
    partial_continuous (F := R) hR
  have hval : IsOpen {p : Params | ‖H p.2 p.1‖ < ε} :=
    isOpen_lt hH.continuous.norm continuous_const
  have hder : IsOpen {p : Params | ‖fderiv ℝ (H p.2) p.1‖ < ε} :=
    isOpen_lt hd.norm continuous_const
  have hb : IsOpen {p : Params | p.1 ∈ Metric.ball 0 r} :=
    Metric.isOpen_ball.preimage continuous_fst
  have hn : IsOpen {p : Params | fderiv ℝ (R p.2) p.1 ≠ 0} :=
    (show IsClosed ({0} : Set Covector) from isClosed_singleton).isOpen_compl.preimage hg
  exact (hval.inter hder).inter (hb.union hn)

private lemma shift_region_zero (f : Plane → Space4) (χ : ContDiffBump (0 : Plane))
    (hr : ∀ x ∈ UnitDisk, fderiv ℝ (radialHeight f) x = 0 → x ∈ Metric.ball 0 χ.rIn)
    {ε : ℝ} (hε : 0 < ε) :
    UnitDisk ×ˢ ({0} : Set Space4) ⊆
      shift_region (shiftDisk χ) (fun a => radialHeight (f + shiftDisk χ a)) χ.rIn ε := by
  have hz : shiftDisk χ 0 = 0 := by
    funext x
    simp [shiftDisk]
  rintro ⟨x, a⟩ ⟨hx, ha⟩
  have ha0 : a = 0 := ha
  subst a
  change (‖shiftDisk χ 0 x‖ < ε ∧ ‖fderiv ℝ (shiftDisk χ 0) x‖ < ε) ∧
    (x ∈ Metric.ball 0 χ.rIn ∨ fderiv ℝ (radialHeight (f + shiftDisk χ 0)) x ≠ 0)
  rw [hz, add_zero]
  refine ⟨by simp [hε], ?_⟩
  by_cases he : fderiv ℝ (radialHeight f) x = 0
  · exact Or.inl (hr x hx he)
  · exact Or.inr he

private lemma tube_at_zero {W : Set Params} (hw : IsOpen W)
    (hsub : UnitDisk ×ˢ ({0} : Set Space4) ⊆ W) :
    ∃ U : Set Space4, IsOpen U ∧ 0 ∈ U ∧ ∀ a ∈ U, ∀ x ∈ UnitDisk, (x, a) ∈ W := by
  obtain ⟨V, U, _, hu, hv, h0, h⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : Plane) 1) isCompact_singleton hw hsub
  exact ⟨U, hu, h0 (Set.mem_singleton _), fun a ha x hx => h ⟨hv hx, ha⟩⟩

private lemma uniform_shift {f : Plane → Space4} (hf : IsSliceDisk f)
    (χ : ContDiffBump (0 : Plane))
    (hr : ∀ x ∈ UnitDisk, fderiv ℝ (radialHeight f) x = 0 → x ∈ Metric.ball 0 χ.rIn)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set Space4, IsOpen U ∧ 0 ∈ U ∧ ∀ a ∈ U, ∀ x ∈ UnitDisk,
      (‖shiftDisk χ a x‖ < ε ∧ ‖fderiv ℝ (shiftDisk χ a) x‖ < ε) ∧
      (x ∈ Metric.ball 0 χ.rIn ∨ fderiv ℝ (radialHeight (f + shiftDisk χ a)) x ≠ 0) :=
  tube_at_zero
    (shift_region_open (H := shiftDisk χ) (R := fun a => radialHeight (f + shiftDisk χ a))
      (shift_smooth χ) (shifted_height_smooth hf.1 χ) χ.rIn ε)
    (shift_region_zero f χ hr hε)

private theorem solution_aux : OMA.R_opg_slice_ribbon_problem_0_R3_H1_R1.H1 := by
  intro f hf
  obtain ⟨χ, hχ, hr⟩ := choose_cutoff hf
  let K := Metric.closedBall (0 : Plane) χ.rOut
  have hk : K ⊆ Metric.ball 0 1 := fun _ hx =>
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hχ)
  refine ⟨K, isCompact_closedBall _ _, hk, ?_⟩
  intro ε hε
  obtain ⟨U, hu, h0, hU⟩ := uniform_shift hf χ hr hε
  obtain ⟨a, ha, hgood⟩ := good_center hf hu h0
  let h := shiftDisk χ a
  have hs : tsupport h ⊆ K := by
    have hsub : Function.support h ⊆ Function.support χ := by
      intro x hx
      change χ x ≠ 0
      intro he
      exact hx (by simp [h, shiftDisk, he])
    exact (closure_mono hsub).trans (le_of_eq χ.tsupport_eq)
  refine ⟨h, (χ.contDiff.smul contDiff_const).neg, hs, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ UnitDisk
    · exact (hU a ha x hx).1
    have hout : x ∉ K := fun hm => hx (Metric.ball_subset_closedBall (hk hm))
    have hc : IsClosed K := Metric.isClosed_closedBall
    have he : h =ᶠ[𝓝 x] 0 := by
      filter_upwards [hc.isOpen_compl.mem_nhds hout] with y hy
      by_contra hn
      exact hy (hs (subset_closure (show y ∈ Function.support h from hn)))
    rw [he.eq_of_nhds, he.fderiv_eq (𝕜 := ℝ)]
    simp [hε]
  · rintro x ⟨hx, hc⟩
    have hin := ((hU a ha x (Metric.ball_subset_closedBall hx)).2).resolve_right
      (fun hn => hn hc)
    have he : radialHeight (f + h) =ᶠ[𝓝 x] radialHeight (fun y => f y - a) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hin] with y hy
      have hone := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp only [radialHeight, Pi.add_apply, h, shiftDisk, hone, one_smul, sub_eq_add_neg]
    have hd : fderiv ℝ (radialHeight (f + h)) =ᶠ[𝓝 x]
        fderiv ℝ (radialHeight (fun y => f y - a)) := by
      filter_upwards [eventually_eventually_nhds.mpr he] with y hy
      exact Filter.EventuallyEq.fderiv_eq hy
    rw [hd.fderiv_eq (𝕜 := ℝ)]
    exact hgood x hx (hd.eq_of_nhds.symm.trans hc)

end OMA

theorem OMA.solution : OMA.R_opg_slice_ribbon_problem_0_R3_H1_R1.H1 := OMA.solution_aux
