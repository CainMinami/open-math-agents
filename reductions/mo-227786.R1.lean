import OMAStatements.S_mo_227786
import Mathlib

/-!
First reduction for mo-227786 (exotic smooth structures on open hyperbolic manifolds).

H1 says exactly this: there are a smooth 4-manifold `R`, a homeomorphism `e : R ≃ₜ E⁴` and a
compact set `K ⊆ R` such that K is contained in no `f '' ball (0 : E⁴) r` for any map
`f : E⁴ → R` that is smooth, injective and a local diffeomorphism, i.e. no smoothly embedded open
ball (the image of a round ball under a smooth open embedding) covers `K`.  This is the large
exotic ℝ⁴ property: in such an `R` a compact set `K` is enclosed by no smoothly embedded
3-sphere bounding a ball, and the images of round balls under smooth open embeddings are the
weakest such enclosures (source: S. K. Donaldson, J. Differential Geom. 18 (1983) 279-315;
M. H. Freedman, J. Differential Geom. 17 (1982) 357-453; R. E. Gompf, J. Differential Geom.
18 (1983) 317-328, as recorded in the literature file of this problem).
H2 says that every compact subset of `E⁴` lies in a round ball.  H2 is ELEMENTARY: it is proved
below as `ball_enclosure`, and is kept as the second hypothesis only because a reduction needs
at least two; H1 is the sole real input.

Why they give the target: take `n = 4`, `M = E⁴` (standard charts) and `N = R`.  `M` is not
compact and carries the complete hyperbolic structure with `p = id`; `e.symm` is a homeomorphism.
If `F : E⁴ → R` were a diffeomorphism, `F` is smooth, injective and a local diffeomorphism, and
`F.symm '' K` is compact, so H2 puts it in a round ball of `E⁴`, hence `K ⊆ F '' ball (0 : E⁴) r`
contradicts H1.
-/

open scoped ContDiff Manifold
open OMA.S_mo_227786

namespace OMA.R_mo_227786_R1

def H1 : Prop :=
  ∃ (R : SmoothManifold 4) (e : R.Carrier ≃ₜ E 4) (K : Set R.Carrier),
    IsCompact K ∧
      ∀ (f : E 4 → R.Carrier), ContMDiff 𝓘(ℝ, E 4) 𝓘(ℝ, E 4) ∞ f → Function.Injective f →
        IsLocalDiffeomorph (𝓘(ℝ, E 4)) (𝓘(ℝ, E 4)) ∞ f →
        ∀ r : ℝ, ¬ K ⊆ f '' Metric.ball (0 : E 4) r

def H2 : Prop :=
  ∀ K : Set (E 4), IsCompact K → ∃ r : ℝ, K ⊆ Metric.ball (0 : E 4) r

/-- H2 is elementary: a compact set of `E⁴` is bounded, hence lies in a round ball. -/
lemma ball_enclosure : H2 := by
  intro K hK
  have hb : Bornology.IsBounded K := hK.isBounded
  rw [Metric.isBounded_iff_subset_closedBall (0 : E 4)] at hb
  obtain ⟨C, hC⟩ := hb
  refine ⟨C + 1, fun x hx => ?_⟩
  have h1 : dist x 0 ≤ C := by
    have := hC hx
    rwa [Metric.mem_closedBall] at this
  rw [Metric.mem_ball]
  linarith

/-- The identity of `E⁴` is a covering map. -/
lemma isCoveringMap_id : IsCoveringMap (id : E 4 → E 4) := by
  intro x
  haveI : Unique ↥(id ⁻¹' {x}) := ⟨⟨x, rfl⟩, fun a => Subtype.ext a.2⟩
  haveI : DiscreteTopology ↥(id ⁻¹' {x}) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have : ({a} : Set ↥(id ⁻¹' {x})) = Set.univ := by
      ext b; simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact Subsingleton.elim b a
    rw [this]; exact isOpen_univ
  refine ⟨inferInstance, Set.univ, trivial, isOpen_univ, by simp, ?_, ?_⟩
  · exact (Homeomorph.prodUnique (↥(Set.univ : Set (E 4))) ↥(id ⁻¹' {x})).symm
  · intro y
    exact congrArg Subtype.val (Homeomorph.apply_symm_apply
      (Homeomorph.prodUnique (↥(Set.univ : Set (E 4))) ↥(id ⁻¹' {x})) y)

/-- The identity of `E⁴` is a local diffeomorphism. -/
lemma isLocalDiffeomorph_id :
    IsLocalDiffeomorph (𝓘(ℝ, E 4)) (𝓘(ℝ, E 4)) ∞ (id : E 4 → E 4) := by
  simpa using Diffeomorph.isLocalDiffeomorph (Diffeomorph.refl (𝓘(ℝ, E 4)) (E 4) ∞)

/-- `E⁴` is not compact. -/
lemma not_isCompact_univ : ¬ IsCompact (Set.univ : Set (E 4)) := by
  intro h
  have hb := h.isBounded
  rw [Metric.isBounded_iff_subset_closedBall (0 : E 4)] at hb
  obtain ⟨r, hr⟩ := hb
  let v : E 4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  let t : ℝ := max r 0 + 1
  have ht : t • v ∈ Metric.closedBall (0 : E 4) r := hr (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hv, mul_one, Real.norm_eq_abs] at ht
  have hpos : (0 : ℝ) < t := by
    have := le_max_right r 0
    dsimp [t]; linarith
  rw [abs_of_pos hpos] at ht
  have hlt : r < t := by
    have := le_max_left r 0
    have := le_max_right r 0
    dsimp [t]; linarith
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_227786.main := by
  intro h1 h2
  obtain ⟨R, e, K, hK, hobs⟩ := h1
  have hhyp : HasCompleteHyperbolicMetric (⟨E 4⟩ : SmoothManifold 4) := by
    refine ⟨id, fun y => ⟨y, rfl⟩, isCoveringMap_id, isLocalDiffeomorph_id, ?_⟩
    intro x y hxy
    exact ⟨Equiv.refl (E 4), hxy, fun z => rfl, fun z w => rfl⟩
  refine ⟨4, by norm_num, ⟨E 4⟩, R, not_isCompact_univ, hhyp, ⟨e.symm⟩, ?_⟩
  rintro ⟨F⟩
  have hK' : IsCompact (F.symm '' K) := hK.image F.symm.continuous
  obtain ⟨r, hr⟩ := h2 (F.symm '' K) hK'
  refine hobs (F : E 4 → R.Carrier) F.contMDiff F.injective
    (Diffeomorph.isLocalDiffeomorph F) r ?_
  intro y hy
  exact ⟨F.symm y, hr ⟨y, hy, rfl⟩, F.apply_symm_apply y⟩

end OMA.R_mo_227786_R1
