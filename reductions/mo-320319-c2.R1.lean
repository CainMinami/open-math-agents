import OMAStatements.S_mo_320319_c2

-- Reduction mo-320319-c2.R1 of Are there exotic twisted doubles of 4-manifolds?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_320319_c2_R1

open OMA.S_mo_320319_c2 Manifold Set Topology Filter
open scoped Manifold ContDiff

/-
Use the punctured blowup idea and the collar correction from the public notes of
@Cameron-Lyons. The key local test here concerns just one ambient manifold. If
two parametrized copies cover it and match pointwise on the boundary, their
Jacobians at the seam have opposite signs. Thus a restriction on *embeddings*
can exclude both a smooth extension and a diffeomorphism between the doubles.

A candidate for the geometric input is the oriented self-sum of a symplectic
four-manifold obtained by blowing up a simply connected one of signature one.
Braungardt and Kotschick (math/0306021, Theorem 4) suggest the Chern numbers
(2k,16k+1) for large k. After one blowup both indices equal 4k-1. A reversed
embedding of the puncture would give a positive exceptional sphere, hence a
positive projective plane summand, contrary to Bauer (math/0204267, Corollary
1.2). These geometric inputs still need proof.
-/

/-- Two copies with the same boundary image. Their parametrizations are free.
A map of the puncture realizes a nontrivial boundary class up to homotopy.
At a common marked image, the signs of any two embedded copies agree. -/
def H1 : Prop :=
  ∃ (X B E : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
    (_ : CompactSpace X) (_ : SimplyConnectedSpace X) (_ : ChartedSpace HalfSpace X)
    (_ : IsManifold (𝓡∂ 4) ∞ X) (_ : TopologicalSpace B) (_ : T2Space B)
    (_ : SecondCountableTopology B) (_ : ChartedSpace (R 3) B) (_ : IsManifold (𝓡 3) ∞ B)
    (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
    (_ : ChartedSpace (R 4) E) (_ : IsManifold (𝓡 4) ∞ E)
    (b : C(B, X)) (p : B) (l r : X → E) (g : B ≃ₜ B) (u : C(X, X)),
    IsBoundaryRealization b ∧ Nonempty (B ≃ₜ Metric.sphere (0 : R 4) 1) ∧
    ¬ ContinuousMap.Homotopic ⟨g, g.continuous⟩ (ContinuousMap.id B) ∧
    ContinuousMap.Homotopic (u.comp b) (b.comp ⟨g, g.continuous⟩) ∧
    let good := fun f : X → E => IsClosedEmbedding f ∧ ContMDiff (𝓡∂ 4) (𝓡 4) ∞ f ∧
      ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) f x)
    (∀ f ∈ [l,r], good f ∧ IsImmersion (𝓡 3) (𝓡 4) ∞ (f ∘ b) ∧
      range (f ∘ b) = range l ∩ range r) ∧
    range l ∪ range r = univ ∧
    let J := fun f : X → E =>
      LinearMap.det (mfderiv (𝓡∂ 4) (𝓡 4) f (b p) : R 4 →L[ℝ] R 4).toLinearMap
    ∀ f k, good f → good k → f (b p) = k (b p) → 0 < J f * J k

/-- Topological realization on a simply connected puncture, up to boundary class.
The expected route is the intersection form on the capped manifold and
Freedman's classification (Friedl et al., arXiv 1910.07372, Theorem 12.2). -/
def H2 : Prop :=
  ∀ (X B : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [SimplyConnectedSpace X] (b : C(B, X)) (g : B ≃ₜ B) (u : C(X, X)),
    IsBoundaryRealization b → Nonempty (B ≃ₜ Metric.sphere (0 : R 4) 1) →
    ¬ ContinuousMap.Homotopic ⟨g, g.continuous⟩ (ContinuousMap.id B) →
    ContinuousMap.Homotopic (u.comp b) (b.comp ⟨g, g.continuous⟩) →
    ∃ (h : X ≃ₜ X) (a : B ≃ₜ B), (∀ z, h (b z) = b (a z)) ∧
      ¬ ContinuousMap.Homotopic ⟨a, a.continuous⟩ (ContinuousMap.id B)

/-- The two isotopy classes of sphere homeomorphisms, with representatives
given by the identity and a map nonhomotopic to it. See the same survey,
Corollary 4.5. -/
def H3 : Prop :=
  ∀ (B : Type) [TopologicalSpace B] (a t : B ≃ₜ B),
    Nonempty (B ≃ₜ Metric.sphere (0 : R 4) 1) →
    ¬ ContinuousMap.Homotopic ⟨a, a.continuous⟩ (ContinuousMap.id B) →
    ∃ k : unitInterval → B ≃ₜ B, Continuous (fun p : B × unitInterval => k p.2 p.1) ∧
      k 0 = t ∧ (k 1 = a ∨ k 1 = Homeomorph.refl B)

/-- The ordinary collar construction. Retain a closed subcollar in the half. -/
def H4 : Prop :=
  ∀ (X B : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X), IsBoundaryRealization b →
    (∃ i : B × unitInterval → X, IsClosedEmbedding i ∧ (∀ z, i (z,0) = b z) ∧
      ∀ p, i p ∈ frontier (range i) → p.2 = 1) ∧
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : T2Space D) (_ : SecondCountableTopology D)
      (_ : ChartedSpace (R 4) D) (_ : IsManifold (𝓡 4) ∞ D),
      IsDouble (D := D) b (Diffeomorph.refl (𝓡 3) B ∞)

variable {X B D E : Type}
    [TopologicalSpace X] [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [TopologicalSpace D] [ChartedSpace (R 4) D] [IsManifold (𝓡 4) ∞ D]
    [TopologicalSpace E] [ChartedSpace (R 4) E] [IsManifold (𝓡 4) ∞ E]
    {b : B → X} {τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B}

/-- Change the right parametrization, leaving the ambient smooth structure fixed. -/
lemma untwist (hE : IsDouble (D := E) b τ)
    (h : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X) (he : ∀ z, h (b z) = b (τ z)) :
    IsDouble (D := E) b (Diffeomorph.refl (𝓡 3) B ∞) := by
  obtain ⟨l, r, em, cov, seam⟩ := hE
  refine ⟨l, r ∘ h, ?_, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact em _ (by simp)
    obtain ⟨hr, sr, ir⟩ := em r (by simp)
    refine ⟨hr.comp h.toHomeomorph.isClosedEmbedding, sr.comp h.contMDiff, fun x => ?_⟩
    rw [mfderiv_comp x (sr.mdifferentiable (by simp) _) (h.contMDiff.mdifferentiable (by simp) _)]
    exact (ir (h x)).comp (h.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rw [Set.range_comp, (show range h = univ from h.surjective.range_eq), Set.image_univ]
    exact cov
  · intro x y
    change l x = r (h y) ↔ ∃ z, x = b z ∧ y = b z
    rw [seam]
    simp only [← he, (show Function.Injective h from h.injective).eq_iff]

/-- Transport the embedded pieces, including the injectivity of their derivatives. -/
lemma transport (hD : IsDouble (D := D) b τ) (a : D ≃ₘ⟮𝓡 4, 𝓡 4⟯ E) :
    IsDouble (D := E) b τ := by
  obtain ⟨l, r, em, cov, seam⟩ := hD
  refine ⟨a ∘ l, a ∘ r, ?_, ?_, ?_⟩
  · intro f hf
    have : ∃ g ∈ [l,r], f = a ∘ g := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with h | h
      · exact ⟨l, by simp, h⟩
      · exact ⟨r, by simp, h⟩
    obtain ⟨g, hg, rfl⟩ := this
    obtain ⟨hg, sg, ig⟩ := em g hg
    refine ⟨a.toHomeomorph.isClosedEmbedding.comp hg, a.contMDiff.comp sg, fun x => ?_⟩
    rw [mfderiv_comp x (a.contMDiff.mdifferentiable (by simp) _) (sg.mdifferentiable (by simp) _)]
    exact (a.mfderivToContinuousLinearEquiv (by simp) (g x)).injective.comp (ig x)
  · rw [Set.range_comp, Set.range_comp, ← Set.image_union, cov, Set.image_univ,
      (show range a = univ from a.surjective.range_eq)]
  · intro x y
    exact a.injective.eq_iff.trans (seam x y)

omit [IsManifold (𝓡∂ 4) ∞ X] in
lemma normal_nonneg (x y : X) :
    0 ≤ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (extChartAt (𝓡∂ 4) x y) :=
  (chartAt HalfSpace x y).property

lemma normal_zero (hb : IsBoundaryRealization b) (z : B) :
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (extChartAt (𝓡∂ 4) (b z) (b z)) = 0 := by
  have h : (𝓡∂ 4).IsBoundaryPoint (b z) := by
    change b z ∈ (𝓡∂ 4).boundary X
    rw [← hb.2.2.2]
    exact mem_range_self _
  apply le_antisymm _ (normal_nonneg _ _)
  by_contra! gt
  have hint : (𝓡∂ 4).IsInteriorPoint (b z) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous |>.mem_nhds gt] with y hy
    exact ⟨⟨y, le_of_lt hy⟩, rfl⟩
  exact ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _ |>.mp h) hint

/-- Two nonnegative functions, zero at the same point, cannot have the same
nonzero derivative on two sets covering the space. Use either value on the overlap. -/
lemma noMin {s t : Set (R 4)} {p : R 4} {f g : R 4 → ℝ} {L : R 4 →L[ℝ] ℝ}
    (hu : s ∪ t = univ) (hp : p ∈ s)
    (hf : HasFDerivWithinAt f L s p) (hg : HasFDerivWithinAt g L t p)
    (zf : f p = 0) (zg : g p = 0) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) :
    L = 0 := by
  classical
  let F := fun x => if x ∈ s then f x else g x
  have hpF : F p = 0 := by simp [F, hp, zf]
  have hm : IsLocalMin F p := by
    filter_upwards with x
    rw [hpF]
    unfold F
    split
    · exact nf x
    · exact ng x
  apply hm.hasFDerivAt_eq_zero
  have h₁ : HasFDerivWithinAt F L s p :=
    hf.congr (fun x hx => if_pos hx) (if_pos hp)
  have h₂ : HasFDerivWithinAt F L (t \ s) p :=
    (hg.mono sdiff_subset).congr (fun x hx => if_neg hx.2) (hpF.trans zg.symm)
  apply (h₁.union h₂).hasFDerivAt
  have eq : s ∪ (t \ s) = univ := by rw [← hu]; exact Set.union_sdiff_self
  rw [eq]
  exact univ_mem

lemma normal_one :
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  simp

/-- The first coordinate has a minimum along the parametrized boundary.
The derivative of the boundary parametrization has rank three. -/
lemma seam_range (hb : IsBoundaryRealization b) (z : B) :
    LinearMap.range ((mfderiv (𝓡 3) (𝓡∂ 4) b z : R 3 →L[ℝ] R 4).toLinearMap) =
      LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap := by
  let v : R 3 →L[ℝ] R 4 := mfderiv (𝓡 3) (𝓡∂ 4) b z
  let q := extChartAt (𝓡 3) z z
  let f := writtenInExtChartAt (𝓡 3) (𝓡∂ 4) z b
  have hv : HasFDerivAt f v q := by
    apply (hb.2.1.mdifferentiable (by simp) z).hasMFDerivAt.2.hasFDerivAt
    simp
  have hm : IsLocalMin ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ f) q := by
    have eq : f q = extChartAt (𝓡∂ 4) (b z) (b z) := by
      simp only [f, q, writtenInExtChartAt, Function.comp_apply,
        PartialEquiv.left_inv _ (mem_extChartAt_source _)]
    filter_upwards with y
    rw [Function.comp_apply, eq, normal_zero hb]
    exact normal_nonneg _ _
  have vanish : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp v = 0 :=
    hm.hasFDerivAt_eq_zero ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp q hv)
  have le : LinearMap.range v.toLinearMap ≤
      LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap := by
    rintro _ ⟨w, rfl⟩
    exact DFunLike.congr_fun vanish w
  apply Submodule.eq_of_le_of_finrank_eq le
  have surj : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap := by
    intro y
    refine ⟨y • EuclideanSpace.single 0 1, ?_⟩
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) _ = y
    rw [map_smul, normal_one]
    simp
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top] at hd
  rw [LinearMap.finrank_range_of_inj (f := v.toLinearMap) (hb.2.2.1 z)]
  simp [R] at hd ⊢
  omega

/-- If a linear map fixes the tangent hyperplane pointwise, its transverse
coefficient equals its determinant. -/
lemma det_normal (F : R 4 →ₗ[ℝ] R 4)
    (h : ∀ x, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x = 0 → F x = x) (y : R 4) :
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (F y) =
      LinearMap.det F * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have ez : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (e 0) = 1 := by simp [e]
  have fix (j : Fin 4) (hj : j ≠ 0) : F (e j) = e j := by
    apply h
    simp [e, Ne.symm hj]
  have tri : (LinearMap.toMatrix e e F).IsLowerTriangular := by
    intro i j hij
    have hj : j ≠ 0 := by change i < j at hij; omega
    have ne : i ≠ j := ne_of_lt hij
    simp [LinearMap.toMatrix_apply, fix j hj, ne]
  have hd : LinearMap.det F = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (F (e 0)) := by
    rw [← LinearMap.det_toMatrix e, Matrix.det_of_isLowerTriangular _ tri]
    simp only [Fin.prod_univ_succ, LinearMap.toMatrix_apply]
    simp [fix]
    simp [e]
  have t := h (y - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y • e 0) (by
    rw [map_sub, map_smul, ez]
    simp)
  rw [map_sub, map_smul] at t
  have a := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) t
  simp only [map_sub, map_smul, smul_eq_mul, ez, ← hd] at a
  linarith

-- Pull the nonnegative normal coordinate back by the inverse on a closed half.
-- The inverse is differentiated only within that half, in ambient coordinates.
omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 4) ∞ E] in
lemma inverse_normal {f : X → E} {x : X} {p : E}
    (hf : IsClosedEmbedding f) (sf : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ f)
    (hp : f x = p) (hx : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (extChartAt (𝓡∂ 4) x x) = 0)
    (A : R 4 ≃L[ℝ] R 4) (hA : (mfderiv (𝓡∂ 4) (𝓡 4) f x : R 4 →L[ℝ] R 4) = A.toContinuousLinearMap) :
    let e := extChartAt (𝓡 4) p
    ∃ u : R 4 → ℝ, u (e p) = 0 ∧ (∀ t, 0 ≤ u t) ∧
      HasFDerivWithinAt u ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp A.symm.toContinuousLinearMap)
        (e.symm ⁻¹' range f) (e p) := by
  classical
  subst p
  let e := extChartAt (𝓡 4) (f x)
  let q := e (f x)
  let d := extChartAt (𝓡∂ 4) x
  let s := e.symm ⁻¹' range f
  let _ : Nonempty X := ⟨x⟩
  let j := Function.invFun f
  let g := j ∘ e.symm
  have hq : e.symm q = f x := e.left_inv (mem_extChartAt_source _)
  have gq : g q = x := by
    simp only [g, Function.comp_apply, hq]
    exact Function.leftInverse_invFun hf.injective x
  have qs : q ∈ s := by
    change e.symm q ∈ range f
    rw [hq]
    exact mem_range_self _
  have eq : ∀ᶠ y in 𝓝[s] q, f (g y) = e.symm y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Function.invFun_eq (show e.symm y ∈ range f from hy)
  have tg : Tendsto g (𝓝[s] q) (𝓝 x) := by
    apply hf.isEmbedding.isInducing.tendsto_nhds_iff.mpr
    have ts : Tendsto e.symm (𝓝 q) (𝓝 (f x)) := by
      have t : Tendsto e.symm (𝓝 q) (𝓝 (e.symm q)) := continuousAt_extChartAt_symm _
      rwa [hq] at t
    exact (ts.mono_left nhdsWithin_le_nhds).congr' (eq.mono (fun _ h => h.symm))
  have td : Tendsto (d ∘ g) (𝓝[s] q) (𝓝[range (𝓡∂ 4)] ((d ∘ g) q)) := by
    rw [Function.comp_apply, gq]
    exact tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_extChartAt x).tendsto.comp tg,
      Eventually.of_forall (fun y => ⟨chartAt HalfSpace x (g y), rfl⟩)⟩
  have h' : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 4) (𝓡 4) x f)
      A.toContinuousLinearMap (range (𝓡∂ 4)) ((d ∘ g) q) := by
    rw [Function.comp_apply, gq, ← hA]
    exact (sf.mdifferentiable (by simp) x).hasMFDerivAt.2
  have heq : ∀ᶠ y in 𝓝[s] q, writtenInExtChartAt (𝓡∂ 4) (𝓡 4) x f ((d ∘ g) y) = y := by
    filter_upwards [eq, tg.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 4) x),
      mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓡 4) (f x))]
      with y hy hy' hyt
    change e (f (d.symm (d (g y)))) = y
    rw [d.left_inv hy', hy, e.right_inv hyt]
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ (d ∘ g), ?_, fun y => normal_nonneg x (g y), ?_⟩
  · change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (d (g q)) = 0
    rw [gq]
    exact hx
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasFDerivWithinAt q
    (HasFDerivWithinAt.of_local_left_inverse td h' qs heq)

-- The transition between the two derivatives fixes the boundary directions.
-- A nonnegative transverse coefficient would let us rescale the two inverse
-- normal coordinates to have identical nonzero derivative at a minimum.
omit [IsManifold (𝓡 4) ∞ E] in
lemma seam_sign {l r : X → E}
    (hb : IsBoundaryRealization b) (z : B)
    (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)
    (sl : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ l) (sr : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ r)
    (il : Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) l (b z) : R 4 →L[ℝ] R 4))
    (ir : Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) r (b z) : R 4 →L[ℝ] R 4))
    (cov : range l ∪ range r = univ) (agree : ∀ w, l (b w) = r (b w)) :
    LinearMap.det (mfderiv (𝓡∂ 4) (𝓡 4) l (b z) : R 4 →L[ℝ] R 4).toLinearMap *
      LinearMap.det (mfderiv (𝓡∂ 4) (𝓡 4) r (b z) : R 4 →L[ℝ] R 4).toLinearMap < 0 := by
  let x := b z
  let L : R 4 →L[ℝ] R 4 := (mfderiv (𝓡∂ 4) (𝓡 4) l x : R 4 →L[ℝ] R 4)
  let Q : R 4 →L[ℝ] R 4 := (mfderiv (𝓡∂ 4) (𝓡 4) r x : R 4 →L[ℝ] R 4)
  let A := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr il)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp il))
  let C := ContinuousLinearEquiv.ofBijective Q
    (LinearMap.ker_eq_bot.mpr ir)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := Q.toLinearMap)).mp ir))
  let F := (A.symm.toContinuousLinearMap.toLinearMap).comp Q.toLinearMap
  have ht : ∀ y, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y = 0 → F y = y := by
    intro y hy
    have mem : y ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap := hy
    rw [← seam_range hb z] at mem
    obtain ⟨v, rfl⟩ := mem
    have eq : l ∘ b = r ∘ b := funext agree
    have eq' := congrArg (β := R 3 →L[ℝ] R 4) (fun f : B → E =>
      (mfderiv (𝓡 3) (𝓡 4) f z : R 3 →L[ℝ] R 4)) eq
    rw [mfderiv_comp z (sl.mdifferentiable (by simp) _) (hb.2.1.mdifferentiable (by simp) _),
      mfderiv_comp z (sr.mdifferentiable (by simp) _) (hb.2.1.mdifferentiable (by simp) _)] at eq'
    let w : R 4 := (mfderiv (𝓡 3) (𝓡∂ 4) b z : R 3 →L[ℝ] R 4) v
    have hw : A w = C w := DFunLike.congr_fun eq' v
    change A.symm (C w) = w
    rw [← hw, A.symm_apply_apply]
  have hdet : L.toLinearMap.comp F = Q.toLinearMap := by
    ext1 y
    exact A.apply_symm_apply (C y)
  have prod : LinearMap.det L.toLinearMap * LinearMap.det F =
      LinearMap.det Q.toLinearMap := by rw [← LinearMap.det_comp, hdet]
  have opp : LinearMap.det F < 0 := by
    by_contra! h
    have hn : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp A.symm.toContinuousLinearMap =
        LinearMap.det F •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp C.symm.toContinuousLinearMap := by
      ext1 y
      have t := det_normal F ht (C.symm y)
      change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (A.symm (C (C.symm y))) = _ at t
      rw [C.apply_symm_apply] at t
      exact t
    let e := extChartAt (𝓡 4) (l x)
    obtain ⟨u, uz, un, ud⟩ := inverse_normal hl sl (x := x) rfl (normal_zero hb z) A rfl
    obtain ⟨v, vz, vn, vd⟩ := inverse_normal hr sr (agree z).symm (normal_zero hb z) C rfl
    have vd' := vd.const_smul (LinearMap.det F)
    rw [← hn] at vd'
    have hu : e.symm ⁻¹' range l ∪ e.symm ⁻¹' range r = univ := by
      rw [← preimage_union, cov, preimage_univ]
    have hp : e (l x) ∈ e.symm ⁻¹' range l := by
      change e.symm (e (l x)) ∈ range l
      rw [e.left_inv (mem_extChartAt_source _)]
      exact mem_range_self _
    have zv : (LinearMap.det F • v) (e (l x)) = 0 := mul_eq_zero_of_right _ vz
    have vanish := noMin hu hp ud vd' uz zv un (fun y => mul_nonneg h (vn y))
    have hz := DFunLike.congr_fun vanish (A (EuclideanSpace.single 0 1))
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (A.symm (A (EuclideanSpace.single 0 1))) = 0 at hz
    rw [A.symm_apply_apply, normal_one] at hz
    exact one_ne_zero hz
  have an : LinearMap.det L.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  change LinearMap.det L.toLinearMap * LinearMap.det Q.toLinearMap < 0
  rw [← prod, ← mul_assoc]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr an) opp

/-- Matching the two images defines a homeomorphism of the boundary.
The immersion criterion gives smoothness in each direction. -/
lemma read_seam {l r : X → E}
    (hb : IsBoundaryRealization b)
    (em : ∀ f ∈ [l,r], (IsClosedEmbedding f ∧ ContMDiff (𝓡∂ 4) (𝓡 4) ∞ f ∧
      ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) f x)) ∧
      IsImmersion (𝓡 3) (𝓡 4) ∞ (f ∘ b) ∧ range (f ∘ b) = range l ∩ range r)
    (cov : range l ∪ range r = univ) :
    ∃ t : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B, IsDouble (D := E) b t := by
  obtain ⟨⟨hl,sl,_⟩, il, el⟩ := em l (by simp)
  obtain ⟨⟨hr,sr,_⟩, ir, er⟩ := em r (by simp)
  let a := (hl.comp hb.1).isEmbedding.toHomeomorph
  let c := (hr.comp hb.1).isEmbedding.toHomeomorph
  let s := Homeomorph.setCongr (el.trans er.symm)
  let t := (a.trans s).trans c.symm
  have eq (z : B) : r (b (t z)) = l (b z) :=
    congrArg Subtype.val (c.apply_symm_apply (s (a z)))
  have it : ContMDiff (𝓡 3) (𝓡 3) ∞ t := by
    refine (ContMDiff.iff_comp_isImmersion ir).mpr ⟨t.continuous, ?_⟩
    rw [show (r ∘ b) ∘ t = l ∘ b from funext eq]
    exact sl.comp hb.2.1
  have jt : ContMDiff (𝓡 3) (𝓡 3) ∞ t.symm := by
    refine (ContMDiff.iff_comp_isImmersion il).mpr ⟨t.symm.continuous, ?_⟩
    have e : (l ∘ b) ∘ t.symm = r ∘ b := by
      funext z
      exact (eq (t.symm z)).symm.trans (congrArg (r ∘ b) (t.apply_symm_apply z))
    rw [e]
    exact sr.comp hb.2.1
  refine ⟨⟨t.toEquiv, it, jt⟩, l, r, fun e he => (em e he).1, cov, ?_⟩
  intro x y
  constructor
  · intro h
    have mem : l x ∈ range (l ∘ b) := by
      rw [el]
      exact ⟨mem_range_self _, y, h.symm⟩
    obtain ⟨z, hz⟩ := mem
    refine ⟨z, (hl.injective hz).symm, hr.injective ?_⟩
    exact h.symm.trans (hz.symm.trans (eq z).symm)
  · rintro ⟨z,rfl,rfl⟩
    exact (eq z).symm

/-- Extend a change of parametrization fixing the frontier by the identity. -/
lemma on_piece {Y A : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace A] [Nonempty A] {i : A → Y} (hi : IsClosedEmbedding i)
    (v : A ≃ A) (cv : Continuous v) (hv : ∀ a, i a ∈ frontier (range i) → v a = a) :
    ∃ V : Y ≃ₜ Y, ∀ a, V (i a) = i (v a) := by
  classical
  let j := Function.invFun i
  have ji : ∀ a, j (i a) = a := Function.leftInverse_invFun hi.injective
  have cj : ContinuousOn j (range i) := by
    apply hi.isEmbedding.isInducing.continuousOn_iff.mpr
    exact continuous_id.continuousOn.congr (by
      rintro _ ⟨a,rfl⟩
      exact congrArg i (ji a))
  let F := (range i).piecewise (i ∘ v ∘ j) id
  have eq (a : A) : F (i a) = i (v a) := by
    simp [F, ji]
  have out (x : Y) (hx : x ∉ range i) : F x = x := by simp [F, hx]
  have cf : Continuous F := by
    apply continuousOn_univ.mp
    apply ContinuousOn.piecewise
    · intro y hy
      have mem := frontier_subset_closure hy.2
      rw [hi.isClosed_range.closure_eq] at mem
      obtain ⟨a, rfl⟩ := mem
      simp [ji, hv a hy.2]
    · rw [hi.isClosed_range.closure_eq, univ_inter]
      exact hi.continuous.comp_continuousOn (cv.comp_continuousOn cj)
    · exact continuous_id.continuousOn
  have bij : Function.Bijective F := by
    let G := (range i).piecewise (i ∘ v.symm ∘ j) id
    have eq' (a : A) : G (i a) = i (v.symm a) := by simp [G, ji]
    have out' (x : Y) (hx : x ∉ range i) : G x = x := by simp [G, hx]
    constructor
    · suffices Function.LeftInverse G F from this.injective
      intro y
      by_cases h : y ∈ range i
      · obtain ⟨a,rfl⟩ := h
        rw [eq, eq', v.symm_apply_apply]
      · rw [out _ h, out' _ h]
    · intro y
      by_cases h : y ∈ range i
      · obtain ⟨a,rfl⟩ := h
        exact ⟨i (v.symm a), by rw [eq, v.apply_symm_apply]⟩
      · exact ⟨y, out y h⟩
  exact ⟨(Equiv.ofBijective F bij).toHomeomorphOfContinuousClosed cf cf.isClosedMap, eq⟩

/-- Compose with the inverse endpoint map on each level of the collar. -/
lemma lift_path {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace Z] [Nonempty Z] {d : Z → Y} {i : Z × unitInterval → Y}
    (hi : IsClosedEmbedding i) (h0 : ∀ z, i (z,0) = d z)
    (edge : ∀ p, i p ∈ frontier (range i) → p.2 = 1)
    (k : unitInterval → Z ≃ₜ Z) (ck : Continuous (fun p : Z × unitInterval => k p.2 p.1))
    (h : Y ≃ₜ Y) (he : ∀ z, h (d z) = d (k 1 z)) :
    ∃ H : Y ≃ₜ Y, ∀ z, H (d z) = d (k 0 z) := by
  let v : Z × unitInterval ≃ Z × unitInterval :=
    { toFun := fun p => (k p.2 ((k 1).symm p.1), p.2)
      invFun := fun p => (k 1 ((k p.2).symm p.1), p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have cv : Continuous v :=
    (ck.comp (((k 1).symm.continuous.comp continuous_fst).prodMk continuous_snd)).prodMk continuous_snd
  have fix : ∀ a, i a ∈ frontier (range i) → v a = a := by
    rintro ⟨z,t⟩ ht
    have ht' : t = 1 := edge _ ht
    change (k t ((k 1).symm z), t) = (z,t)
    rw [ht', Homeomorph.apply_symm_apply]
  obtain ⟨V,hV⟩ := on_piece hi v cv fix
  refine ⟨h.trans V, fun z => ?_⟩
  rw [Homeomorph.trans_apply, he, ← h0, hV]
  change i (k 0 ((k 1).symm (k 1 z)), 0) = _
  rw [Homeomorph.symm_apply_apply, h0]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_320319_c2.main := by
  intro geom topol iso dbl contrary
  obtain ⟨X,B,E,tx,hx,sx,cx,sc,ax,mx,tb,hb,sb,ab,mb,te,he,se,ae,me,
    b,p,l,r,g,u,hbnd,hsph,hg,hu,halves,cover,sign⟩ := geom
  have : Nonempty B := ⟨p⟩
  obtain ⟨t, tw⟩ := read_seam hbnd (l := l) (r := r) halves cover
  have impossible : ¬ IsDouble (D := E) b (Diffeomorph.refl (𝓡 3) B ∞) := by
    rintro ⟨f,k,good,cov,seam⟩
    have agree (z : B) : f (b z) = k (b z) := (seam _ _).mpr ⟨z,rfl,rfl⟩
    have hf := good f (by simp)
    have hk := good k (by simp)
    have opp := seam_sign hbnd p hf.1 hk.1 hf.2.1 hk.2.1 (hf.2.2 _) (hk.2.2 _) cov agree
    exact (not_lt_of_gt opp) (sign f k hf hk (agree p))
  obtain ⟨h,a,ha,ha'⟩ := topol X B b g u hbnd hsph hg hu
  obtain ⟨k,ck,ek,fin⟩ := iso B a t.toHomeomorph hsph ha'
  obtain ⟨⟨i,hi,h0,edge⟩,D,td,hd,sd,ad,md,ordinary⟩ := dbl X B b hbnd
  have extend : ∃ H : X ≃ₜ X, ∀ z, H (b z) = b (t z) := by
    have aux : ∃ H : X ≃ₜ X, ∀ z, H (b z) = b (k 0 z) := by
      rcases fin with e | e
      · exact lift_path hi h0 edge k ck h (by rw [e]; exact ha)
      · exact lift_path hi h0 edge k ck (Homeomorph.refl X) (by rw [e]; intro; rfl)
    rw [ek] at aux
    exact aux
  have noSmooth : ¬ ∃ H : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X, ∀ z, H (b z) = b (t z) := by
    rintro ⟨H,hH⟩
    exact impossible (untwist tw H hH)
  obtain ⟨d⟩ := contrary X B D E b t hbnd extend noSmooth ordinary tw
  exact impossible (transport ordinary d)

end OMA.R_mo_320319_c2_R1
