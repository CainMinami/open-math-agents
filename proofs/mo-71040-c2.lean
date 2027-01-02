import OMAStatements.S_mo_71040_c2

open OMA.S_mo_71040_c2
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_71040_c2.main := by
  intro X Y _ _ _ _ _ _
  have intertwine (f : X →L[ℝ] Y) (y : Y) :
      pull f (toDual ℝ Y y) = toDual ℝ X (f.adjoint y) := by
    ext x
    exact (adjoint_inner_left f x y).symm
  constructor
  · constructor
    · intro f g h
      change pull f = pull g at h
      have e : f.adjoint = g.adjoint := by
        ext y
        apply (toDual ℝ X).injective
        rw [← intertwine, ← intertwine, h]
      simpa only [adjoint_adjoint] using congrArg (fun a : Y →L[ℝ] X => a.adjoint) e
    · intro T
      let g : Y →L[ℝ] X := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp (toDual ℝ Y).toContinuousLinearEquiv.toContinuousLinearMap)
      refine ⟨g.adjoint, ?_⟩
      change pull g.adjoint = T
      apply ContinuousLinearMap.ext
      intro φ
      obtain ⟨y, rfl⟩ := (toDual ℝ Y).surjective φ
      rw [intertwine, adjoint_adjoint]
      exact (toDual ℝ X).apply_symm_apply _
  · intro f
    constructor
    · intro φ
      rw [← intertwine, LinearIsometryEquiv.apply_symm_apply]
    · constructor
      · intro h x z
        have e := DFunLike.congr_fun (h x) z
        exact e
      · intro h x
        ext z
        exact h x z
